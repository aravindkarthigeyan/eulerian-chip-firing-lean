"""Rebuild this project in an empty directory, check the named declarations,
and replay the compiled modules. Requires Lean, Git, Python 3.10+ and the
pinned SSGinP dependency and compiled Mathlib. No existing files are deleted.
"""
import argparse
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile
import json
import hashlib
from contextlib import nullcontext

ROOT = Path(__file__).resolve().parents[1]
REV = "6bfd816a9c2240a99eb47410552b26b89501ab2c"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(command, env=None, stdin=None):
    result = subprocess.run([str(a) for a in command], cwd=ROOT, env=env,
                            encoding="utf-8", errors="replace", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, input=stdin)
    if result.returncode:
        print(result.stdout)
        raise SystemExit(f"{command[0]} failed with exit code {result.returncode}")
    return result.stdout


def modules():
    order, done = [], set()
    def visit(name):
        if name in done:
            return
        done.add(name)
        path = Path(*name.split(".")).with_suffix(".lean")
        text = (ROOT/path).read_text(encoding="utf-8")
        imported = re.findall(r"(?m)^import (ChipFiring(?:\.\w+)*)\s*$", text)
        for dep in imported:
            visit(dep)
        order.append(path)
    visit("ChipFiring")
    local = {p.relative_to(ROOT) for p in (ROOT/"ChipFiring").rglob("*.lean")}
    if local - set(order):
        raise SystemExit(f"Modules missing from the root import: {local-set(order)}")
    return order


def source_check(paths):
    # Conservative lexical scan, separate from the Lean axiom audit.
    bad = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx)\b")
    for path in paths:
        text = (ROOT/path).read_text(encoding="utf-8")
        comments = re.compile(r"/-.*?-/|--[^\n]*", re.DOTALL)
        code = comments.sub(lambda m: "\n"*m[0].count("\n"), text)
        for i, line in enumerate(code.splitlines(), 1):
            if m := bad.search(line):
                raise SystemExit(f"{path}:{i}: review '{m[0]}'")
    print(f"Source scan passed for {len(paths)} files", flush=True)


def check_axioms(report, count):
    requested = re.findall(r"(?m)^#print axioms (\S+)", (ROOT/"Audit.lean").read_text(encoding="utf-8"))
    got = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    empty = re.findall(r"'([^']+)' does not depend on any axioms", report)
    if not requested or sorted(requested) != sorted([n for n, _ in got]+empty):
        raise SystemExit("Missing or unexpected axiom reports")
    for name, axioms in got:
        extras = {s.strip() for s in axioms.split(",") if s.strip()} - ALLOWED
        if extras:
            raise SystemExit(f"Unexpected axioms for {name}: {extras}")
    all_local = re.search(r"Checked (\d+) local declarations including (\d+) theorems in (\d+) modules\.", report)
    if not all_local or int(all_local[3]) != count or int(all_local[2]) < len(requested):
        raise SystemExit("Incomplete local declaration traversal")
    print(all_local[0], flush=True)
    print(f"All {len(requested)} named declarations use only the allowed Lean axioms.", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--packages", type=Path, default=ROOT/".lake"/"packages",
                    help="Lake packages directory with compiled dependencies")
    ap.add_argument("--bin", type=Path, help="directory containing lean and leanchecker")
    ap.add_argument("--threads", type=int, default=2)
    ap.add_argument("--skip-replay", action="store_true")
    ap.add_argument("--reports", type=Path, help="optional folder for plain text transcripts")
    ap.add_argument("--fresh-kernel", action="store_true",
                    help="also replay all declarations reachable from the root in a fresh environment")
    ap.add_argument("--keep", type=Path, help="persistent, initially nonexistent output directory")
    ap.add_argument("--deps", type=Path, default=ROOT/".deps", help="dependency work directory")
    ap.add_argument("--lake", action="store_true", help="use SSGinP from the Lake package directory")
    opt = ap.parse_args()
    path = opt.packages.resolve()
    paths = modules()
    extras = [Path("Audit.lean"), Path("CheckExamples.lean"), Path("Verify.lean")]
    source_check(paths + extras)
    dep = path/"SSGinP" if opt.lake else opt.deps.resolve()/"ssg"
    built = dep/".lake"/"build"/"lib"/"lean" if opt.lake else opt.deps.resolve()/"build"
    if not (path/"mathlib").is_dir() or not built.is_dir():
        sys.exit("Set up the dependencies first. See README.md.")
    rev = run(["git", "-C", dep, "rev-parse", "HEAD"]).strip()
    if rev != REV:
        sys.exit(f"SSGinP revision {rev} does not match {REV}")
    if run(["git", "-C", dep, "status", "--porcelain", "--untracked-files=no"]).strip():
        sys.exit("SSGinP has local changes")
    print("BitStack library", rev, flush=True)
    packages = json.loads((dep/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    lib = [built]
    for pkg in packages:
        src = path/pkg["name"]
        ref = run(["git", "-C", src, "rev-parse", "HEAD"]).strip()
        if ref != pkg["rev"]:
            sys.exit(f"{pkg['name']} at {ref}, expected {pkg['rev']}")
        if run(["git", "-C", src, "status", "--porcelain", "--untracked-files=no"]).strip():
            sys.exit(f"{pkg['name']} has local changes")
        lib.append(src/".lake"/"build"/"lib"/"lean")
        print("Pinned", pkg["name"], ref, flush=True)
    env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip())
    if opt.bin:
        env["PATH"] = str(opt.bin.resolve())+os.pathsep+env["PATH"]
    env["LEAN_NUM_THREADS"] = str(max(1, opt.threads))
    lean = str(opt.bin.resolve()/"lean") if opt.bin else "lean"
    checker = str(opt.bin.resolve()/"leanchecker") if opt.bin else "leanchecker"
    version = run([lean, "--version"], env).strip()
    if "version 4.35.0," not in version:
        raise SystemExit("Expected Lean 4.35.0")
    print(version, flush=True)
    if opt.reports:
        opt.reports.mkdir(parents=True, exist_ok=True)
    def digest():
        files = paths+extras
        h = hashlib.sha256()
        for file in sorted(files, key=Path.as_posix):
            h.update(file.as_posix().encode("utf-8")+b"\0")
            h.update((ROOT/file).read_text(encoding="utf-8").encode("utf-8")+b"\0")
        return h.hexdigest()

    before = digest()
    print("Lean source digest (UTF-8, LF)", before, flush=True)
    if opt.keep:
        opt.keep.mkdir(parents=True, exist_ok=False)
    with (nullcontext(opt.keep.resolve()) if opt.keep else
          tempfile.TemporaryDirectory(prefix="chip-firing-")) as folder:
        out = Path(folder)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *lib]))
        for i, src in enumerate(paths, 1):
            dest = out/src.with_suffix(".olean")
            dest.parent.mkdir(exist_ok=True, parents=True)
            output = run([lean, f"-j{max(1,opt.threads)}", "-o", dest, src], env)
            print(f"[{i}/{len(paths)}] {src.as_posix()}", flush=True)
            if output.strip():
                print(output, flush=True)
        examples = run([lean, f"-j{max(1,opt.threads)}", "--run", "CheckExamples.lean"], env)
        if examples.count("Both answers and both negative controls passed.") != 5:
            sys.exit("Checker examples did not finish")
        print(examples, end="", flush=True)
        if opt.reports:
            (opt.reports/"examples.txt").write_text(examples, encoding="utf-8")
        sys.path.insert(0, str(ROOT/"examples"))
        from wire_cases import cases as chip_cases
        qs = list(chip_cases())
        expected = [r for _, r in qs]
        command = [lean, f"-j{max(1,opt.threads)}", "--run", "Verify.lean"]
        actual = run(command, env, "".join(q+"\n" for q, _ in qs)).splitlines()
        if actual != expected:
            raise SystemExit("Verify.lean response mismatch: " + str([
                (i, a[:50], b[:50]) for i, (a, b) in enumerate(zip(actual, expected)) if a != b
            ][:3]) + f", lengths {len(actual)} and {len(expected)}")
        msg = f"Verify.lean passed {len(expected)} cases including malformed inputs."
        print(msg, flush=True)
        if opt.reports:
            (opt.reports/"Verify.txt").write_text(msg+"\n", encoding="utf-8")
        audit = run([lean, f"-j{max(1,opt.threads)}", "Audit.lean"], env)
        check_axioms(audit, len(paths))
        if opt.reports:
            (opt.reports/"axioms.txt").write_text(audit, encoding="utf-8")
        env["LEAN_NUM_THREADS"] = "1"
        if not opt.skip_replay:
            log = run([checker, "-v", "ChipFiring"], env)
            expected = {".".join(src.with_suffix("").parts) for src in paths}
            replayed = set(re.findall(r"(?m)^replaying (\S+)", log))
            if replayed != expected:
                sys.exit(f"Replay mismatch: {replayed ^ expected}")
            print(f"Kernel replay passed for {len(expected)} modules.", flush=True)
            if opt.reports:
                (opt.reports/"replay.txt").write_text(log, encoding="utf-8")
        else:
            print("Module replay was skipped.", flush=True)
        if opt.fresh_kernel:
            log = run([checker, "-v", "--fresh", "ChipFiring"], env)
            print("Replay into a fresh kernel environment passed.", flush=True)
            if opt.reports:
                (opt.reports/"fresh.txt").write_text(log+"Exit status 0\n", encoding="utf-8")
        if digest() != before:
            sys.exit("Lean sources changed during verification")
        print("Input digest confirmed.", flush=True)


if __name__ == "__main__":
    main()
