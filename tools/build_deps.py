"""Compile the upstream bit and price-game imports against prebuilt Mathlib.

Uses an existing compatible Lake package directory without writing to it.
This script writes only to the local .deps/build directory. It is an
alternative to running Lake, useful for checking the dependencies separately.
"""
import argparse
from pathlib import Path
import subprocess
import re
import json
import os
import sys
import time

BASE = Path(__file__).resolve().parents[1]
ROOT = BASE / ".deps" / "ssg"
OUT = BASE / ".deps" / "build"
REPO = "https://github.com/IsaacRudich/SimpleStochasticGamesInP.git"
PIN = "6bfd816a9c2240a99eb47410552b26b89501ab2c"
LEAN = "leanprover/lean4:v4.35.0"


def capture(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def modules(initial):
    """Return the transitive project imports of the named roots, in order."""
    done = set()
    order = []

    def visit(name):
        if name in done or name.split(".")[0] not in {"OAI", "SSGinP", "Solution"}:
            return
        done.add(name)
        path = Path(*name.split(".")).with_suffix(".lean")
        source = (ROOT/path).read_text(encoding="utf-8")
        for dep in re.findall(r"(?m)^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", source):
            visit(dep)
        order.append(path)
    for name in initial:
        visit(name)
    return order


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("packages", type=Path)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--fresh", action="store_true")
    opts = ap.parse_args()
    if not ROOT.exists():
        ROOT.parent.mkdir(exist_ok=True)
        subprocess.run(["git", "clone", REPO, str(ROOT)], check=True)
        subprocess.run(["git", "checkout", "--detach", PIN], cwd=ROOT, check=True)
    if capture("git", "rev-parse", "HEAD", cwd=ROOT) != PIN:
        sys.exit("Upstream dependency at unexpected commit")
    if capture("git", "status", "--porcelain", "--untracked-files=no", cwd=ROOT):
        sys.exit("Upstream dependency has local changes")
    print("Upstream source", PIN, flush=True)
    os.environ["ELAN_TOOLCHAIN"] = LEAN
    version = capture(opts.lean, "--version", cwd=ROOT)
    print(version, flush=True)
    if "version 4.35.0," not in version:
        sys.exit("Wrong Lean toolchain")
    OUT.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_NUM_THREADS"] = str(opts.jobs)
    deps = [str(OUT)]
    pkgs = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    for pkg in pkgs:
        src = opts.packages.resolve()/pkg["name"]
        rev = capture("git", "rev-parse", "HEAD", cwd=src)
        if rev != pkg["rev"]:
            sys.exit(f"{pkg['name']} at {rev}, expected {pkg['rev']}")
        deps.append(str(src/".lake"/"build"/"lib"/"lean"))
    print(f"Verified {len(pkgs)} dependency revisions", flush=True)
    os.environ["LEAN_PATH"] = os.pathsep.join(deps)
    imports = set()
    for local in (BASE/"ChipFiring").rglob("*.lean"):
        imports.update(re.findall(r"(?m)^import ((?:SSGinP|OAI)\.[\w.]+)", local.read_text(encoding="utf-8")))
    if not imports:
        sys.exit("No upstream imports found")
    seq = modules(sorted(imports))
    print(f"{len(seq)} modules in dependency closure", flush=True)
    for i, path in enumerate(seq, 1):
        target = (OUT/path).with_suffix(".olean")
        if not opts.fresh and target.is_file():
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        print(f"[{i}/{len(seq)}] {path}", flush=True)
        proc = subprocess.run([opts.lean, f"-j{opts.jobs}", "-o", str(target), str(path)],
                              cwd=ROOT)
        if proc.returncode:
            sys.exit(proc.returncode)
        print(f"   ok {time.monotonic()-start:.2f}s", flush=True)
    print("Dependency build complete", flush=True)


if __name__ == "__main__":
    main()
