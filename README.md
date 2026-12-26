# The Chip-Firing Halting Problem on Eulerian Multigraphs Is in P

[Read the paper (PDF)](paper/eulerian-chip-firing.pdf) · [Main theorem](ChipFiring/Halting.lean) · [Formal proof snapshot](https://github.com/aravindkarthigeyan/eulerian-chip-firing-lean/tree/d7813f8f8907fa3133dbfed295ce4a8c9761a74d) · [Verification records](verification/)

Given an explicit Eulerian multigraph and a chip configuration, can legal firing continue forever? **A deterministic polynomial-time Turing machine decides the answer even when multiplicities and piles are binary.** For a terminating game it computes the exact number of firings at each vertex, the length and the stable configuration. For a nonterminating game it can return a short certificate.

This addresses [Problem 22 of Hujter, Kiss and Tóthmérész](https://arxiv.org/pdf/1507.03209v4#page=13) and the undirected case in [Hujter’s Conjecture 1.1](https://egres.elte.hu/tr/egres-17-01.pdf#page=3). The time bound is polynomial in the length of the input. The proof makes no claim of strong polynomiality or practical speed.

## A four-vertex example

Take a path with edge multiplicities `M, 1, M` for any positive integer `M`. Each edge contributes an arc in both directions.

| Initial piles | Outcome | Firing counts | Length | Final piles |
| --- | --- | --- | --- | --- |
| `(M, M, 0, 0)` | Halts | `(M+1, M, 0, 0)` | `2M+1` | `(0, M, M, 0)` |
| `(M, M+1, 0, 0)` | Infinite | — | — | — |

[Lean proves both statements for every positive M](ChipFiring/Examples/Bottleneck.lean). Run the example with Python 3.10 or later. The commands use only the standard library.

```sh
python examples/chipfiring.py --path 17
python examples/test_chips.py
```

The first command prints two certificates. With 17 parallel edges in each outer bundle the terminating case takes 35 moves. The second command compares certificates with finite-state exploration on 5,256 small instances and 300 additional seeded multigraphs.

## How the proof works

1. [Least action](ChipFiring/Dynamics.lean) identifies the odometer as the least nonnegative integer solution of a system of inequalities. [Degree balance](ChipFiring/Balance.lean) turns each inequality into a downward test on coordinate differences.
2. [A height bound](ChipFiring/Height.lean) restricts the search to a box whose endpoints have polynomially many bits.
3. [Last increments](ChipFiring/Potential.lean) give a witness of failure. [Rounding price differences](ChipFiring/Prices.lean) lets one local calculation answer each query for either outcome. The [closed bit program](ChipFiring/Machine/Recovery.lean) accounts for every reply.
4. [Least-solution recovery](ChipFiring/Machine/Solution.lean) uses coordinate comparisons and binary search. [Checking leastness](ChipFiring/Peeling.lean) takes at most one round per vertex.

## Formal statements

All names below are in the `ChipFiring` namespace. The decision statements use Mathlib’s `Turing.TM2ComputableInPolyTime` with finite stack alphabets. Input words are raw bit strings. Output words for the function theorems also use the identity encoding.

| Target | Lean declaration |
| --- | --- |
| Eulerian halting, with the machine type expanded | [`eulerian_halting_in_P`, `explicit_machine`](ChipFiring/Halting.lean) |
| Symmetric matrices and infinite play | [`undirected_halting_in_P`, `eulerian_nontermination_in_P`](ChipFiring/Halting.lean) |
| Exact binary output | [`stabilization_in_FP`, `explicit_stabilizer`](ChipFiring/Stabilization.lean) |
| Signed piles with a literal threshold | [`signed_eulerian_halting_in_P`](ChipFiring/Results.lean), [`signed_stabilization_in_FP`](ChipFiring/Constructive.lean) |
| Certificate production | [`halting_certificates_in_FP`](ChipFiring/Constructive.lean) |
| Executable word checker | [`Pile.check_words_sound`, `Pile.check_generated`](ChipFiring/VerifyWords.lean) |

The [ordinary encoding](ChipFiring/Encoding.lean) represents a nonempty square matrix and a nonnegative pile at every vertex. Equal incoming and outgoing degree is required at each vertex. Loops count toward the threshold, isolated vertices are inert and connectivity is optional. The [signed variant](ChipFiring/Ledger.lean) uses the literal threshold even at degree zero. Both ordinary decision languages reject malformed or unbalanced inputs.

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan), Git and Python 3.10+. Run from the repository root. The first build can take time and disk space for Mathlib and the pinned upstream formalization.

```sh
git clone https://github.com/aravindkarthigeyan/eulerian-chip-firing-lean.git
cd eulerian-chip-firing-lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run CheckExamples.lean
```

[The verification script](tools/verify.py) checks dependency revisions, scans the local sources, rebuilds the 49 library modules into an empty directory, runs checker tests and the axiom audit, and replays the local modules with `leanchecker`. The optional additional fresh replay checks the imported environment as well. The release used prebuilt pinned dependencies and rebuilt every local module.

```sh
python tools/verify.py --lake --fresh-kernel --reports .build/reports
```

[The axiom audit](verification/axioms.txt) covered 1,262 local declarations including 816 theorems. It also printed 405 named checks including the imported search theorem. Only `propext`, `Classical.choice` and `Quot.sound` were allowed. See the [checker cases](verification/Verify.txt) and [enumeration results](verification/enumeration.txt).

## Use the executable verifier

```sh
python examples/chipfiring.py --path 17 --wire | lake env lean --run Verify.lean
lake env python examples/cross_check.py
```

Each line holds two binary strings separated by one space. [`Verify.lean`](Verify.lean) prints `REJECT` for invalid data, `0` for certified nontermination or a word beginning with `1` for a certified stabilization. Section 8 of the paper describes the encoding. The second command checks a valid witness and an invalid firing vector for every instance in the exhaustive small test set.

The Python front end also accepts `--json examples/path.json` or `--json examples/cycle.json`. JSON files can supply a `counts` or `prices` vector. Searching without a supplied certificate in JSON mode requires the optional `z3-solver` package. This demonstration has no polynomial-time guarantee. The complexity proof uses extremal sign recovery. The runnable Lean program checks certificates, and the search algorithm is formalized as a machine-existence theorem.

## Paper and dependencies

Build the [source](paper/main.tex) with the [figure](paper/path.pdf) beside it. Run `pdflatex -no-shell-escape main.tex` twice from `paper/`.

The project uses Lean 4.35.0, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and [Isaac Rudich’s port](https://github.com/IsaacRudich/SimpleStochasticGamesInP/tree/6bfd816a9c2240a99eb47410552b26b89501ab2c) of the formal search and simulation infrastructure from OpenAI’s [Strongly polynomial linear programming](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf). The exact dependency revisions are in [lake-manifest.json](lake-manifest.json). The dependencies are fetched separately and retain their own licenses.

**Contributor** · [aravindkarthigeyan](https://github.com/aravindkarthigeyan). The contributor directed this project. OpenAI Codex produced the mathematical development, Lean proofs and paper with the aid of Lean and Python. The paper is a preprint. The verification records document machine checks and make no claim of peer review or priority.
