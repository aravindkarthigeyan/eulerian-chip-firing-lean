# Verification record

The [proof snapshot](https://github.com/aravindkarthigeyan/eulerian-chip-firing-lean/tree/d7813f8f8907fa3133dbfed295ce4a8c9761a74d) contains the Lean sources used for these checks. Compiled files and dependency checkouts are excluded from the repository. The verification run used Lean 4.35.0 on Windows with prebuilt, pinned Lake packages and a new output directory for all local modules.

| Evidence | What was checked |
| --- | --- |
| [Build transcript](build.txt) | Toolchain version, dependency revisions, source digest before and after the run, all 49 library modules |
| [Assumptions](axioms.txt) | 405 named declarations and a traversal of the 1,262 local declarations, including 816 theorems |
| [Module replay](replay.txt) | The modules replayed by `leanchecker -v ChipFiring` match the local import closure |
| [Fresh replay](fresh.txt) | `leanchecker -v --fresh ChipFiring` finished with exit status zero |
| [Large multiplicities](examples.txt) | Both outcomes and negative controls for five parameter choices up to 2²⁵⁶ |
| [Word tests](Verify.txt) | 62 expected responses, including malformed words |
| [Independent enumeration](enumeration.txt) | Legal state graphs on 5,256 small inputs, 300 seeded multigraphs and a family of paths |
| [Lean cross-check](wire-enumeration.txt) | 5,256 correct reports and 5,256 rejected firing vectors checked by the Lean executable |

## Reproduction

After following the [build instructions](../README.md#reproduce-the-checks), run the following from the project root. These commands keep fresh output outside this directory.

```sh
python tools/verify.py --lake --fresh-kernel --reports .build/reports
python examples/test_chips.py
lake env python examples/cross_check.py
```

The release run supplied its existing package directory with `--packages` and used the matching Lean toolchain via `--bin`. On a standard Lake checkout the defaults suffice. Kernel replay can take time. The order of module names in verbose logs may vary.

## Source identity

The digest below covers 52 Lean files, comprising the 49 library modules and `Audit.lean`, `CheckExamples.lean` and `Verify.lean`. For each file in lexicographic order, [the script](../tools/verify.py) appends its repository-relative path with forward slashes, a zero byte, its UTF-8 contents normalized to LF, and another zero byte. It computes SHA-256 over the concatenation.

```text
977ce4ae466c2a6469f54941cd3dc54acd23a30d28906c3eb72321d612bdf594
```

[Audit.lean](../Audit.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. Its traversal includes private helpers and generated declarations in the local modules. The separate finite tests exercise the executable interface and the examples. The polynomial time bounds come from the machine theorems in [Halting.lean](../ChipFiring/Halting.lean), [Stabilization.lean](../ChipFiring/Stabilization.lean) and [Constructive.lean](../ChipFiring/Constructive.lean).
