# Kourovka in Lean

[![Lean proofs](https://github.com/alunik/kourovka-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/alunik/kourovka-lean/actions/workflows/lean.yml)
[![16.68 word maps](https://github.com/alunik/kourovka-lean/actions/workflows/word-maps.yml/badge.svg)](https://github.com/alunik/kourovka-lean/actions/workflows/word-maps.yml)

Complete, kernel-checked Lean proofs answering selected problems from
[*The Kourovka Notebook*](https://arxiv.org/abs/1401.0300v46).
Each entry connects the original question to a precise formal statement,
its proof, and reproducible verification instructions.

**14 December 2026.** The [fifth Nilradical v2.0.0 collection](docs/nilradical-v2/round-5.md)
adds 15 standalone Lean projects. Each includes a proof sketch, a statement comparison,
references and instructions for checking the proof.

**13 December 2026.** The [fourth Nilradical v2.0.0 collection](docs/nilradical-v2/round-4.md)
adds 13 standalone Lean projects. Each includes a proof sketch, a statement comparison,
references and instructions for checking the proof.

**12 December 2026.** The [third Nilradical v2.0.0 collection](docs/nilradical-v2/round-3.md)
adds 14 standalone Lean projects. Each includes a proof sketch, a statement comparison,
references and instructions for checking the proof.

**12 December 2026.** The [second Nilradical v2.0.0 collection](docs/nilradical-v2/round-2.md)
adds 29 standalone Lean projects, each with a mathematical sketch, a comparison
with the original question and instructions for checking the proof.

**December 2026.** The [Nilradical v2.0.0 collection](docs/nilradical-v2/README.md)
contains 29 standalone Lean projects, with mathematical notes, original
problem references, source manifests and per-project build instructions.
Run Lake inside the relevant project to check its proof.

The solutions to Problems **21.3 (first question), 21.38, 21.40, 21.44,
21.68 and 21.106** are by **[Nilradical v0](https://nilradical.ai)**.
See the [result and verification record](docs/nilradical-v0.md).
The complex and real projective-linear cases of **16.68** are by
**Nilradical v1.0.0**; see their [accepted formal proofs](docs/nilradical-16.68/README.md).
The results for **21.35 and 21.53** are by **Nilradical v1.0.0**; see the
[21.35 conditional formalization](docs/nilradical-21.35/README.md) and
[21.53 accepted proof](docs/nilradical-21.53/README.md).
Problem 21.29 remains credited to Aluna Rizzoli and Adam R. Thomas.
Problem 21.99 is retained as an independent formalized counterexample,
but excluded from the Nilradical discovery catalogue because another
complete solution exists and public priority is unresolved.

## Use the results

You are welcome to use the Nilradical results and publish your own
mathematical work. No permission or coauthorship of the agent, its developer,
or its project team is required. Publication credit belongs to the people
doing the mathematical work; cite the results and prior work you build on.
See the [research and credit policy](docs/research-and-credit.md), including
how to [report missing or mistaken credit](docs/credit-corrections.md).

## Problems

| Problem | Answer and scope | Statement | Final theorem |
| --- | --- | --- | --- |
| [16.68](Kourovka/Problem1668/README.md) | **Affirmative** for every nonidentity two-variable word on PSL₂(ℂ), more generally over any algebraically closed characteristic-zero field; **negative** on PSL₂(ℝ), by an explicit word | [Complex statement](Kourovka/Problem1668/Complex/WordMaps/Surjectivity.lean), [real word](Kourovka/Problem1668/Real/RealWord/Definitions.lean) | [`WordMaps.complex_word_surjective`](Kourovka/Problem1668/Complex/WordMaps/Surjectivity.lean), [`RealWord.exists_nontrivial_nonsurjective_word`](Kourovka/Problem1668/Real/RealWord/Counterexample.lean) |
| [21.3, first question](Kourovka/Problems/P21_03/README.md) | **Affirmative** for symmetric and alternating groups in all sufficiently large degrees; no explicit cutoff | [Lean statement](Kourovka/Problems/P21_03/Statement.lean) | [`Kourovka.P21_03.firstQuestion`](Kourovka/Problems/P21_03/Solution.lean) |
| [21.29](Kourovka/Problems/P21_29/README.md) | **Negative**, by a primitive affine counterexample of degree 19,683 | [Lean statement](Kourovka/Problems/P21_29/Statement.lean) | [`Kourovka.P21_29.not_notebookStatement`](Kourovka/Problems/P21_29/Solution.lean) |
| [21.35](Kourovka/Problem2135/README.md) | **Affirmative** for every multilinear commutator word; Lean retains two explicitly approved published structural results as hypotheses | [Lean statement](Kourovka/Problem2135/Kourovka2135/Statement.lean) | [`Kourovka2135.problem2135`](Kourovka/Problem2135/Kourovka2135/ProblemComplete.lean) |
| [21.38](Kourovka/Problems/P21_38/README.md) | **Affirmative**: an infinite group of ordinary spread exactly one | [Lean statement](Kourovka/Problems/P21_38/Statement.lean) | [`Kourovka.P21_38.notebookStatement`](Kourovka/Problems/P21_38/Solution.lean) |
| [21.40](Kourovka/Problems/P21_40/README.md) | **Affirmative**: every rational linear group with finitely many automorphism orbits has a normal torsion-free nilpotent subgroup of explicitly bounded finite index | [Lean statement](Kourovka/Problems/P21_40/Statement.lean) | [`Kourovka.P21_40.notebookStatement`](Kourovka/Problems/P21_40/Solution.lean) |
| [21.44](Kourovka/Problems/P21_44/README.md) | **Affirmative**: a two-generated dense subgroup of subexponential growth in the infinite iterated natural degree-five alternating wreath product | [Lean statement](Kourovka/Problems/P21_44/Statement.lean) | [`Kourovka.P21_44.notebookStatement`](Kourovka/Problems/P21_44/Solution.lean) |
| [21.53](Kourovka/Problem2153/README.md) | **Negative**: a whole involution-class permutation preserves colours 2 and 3 but changes an edge from 5 to 7 | [Lean statement](Kourovka/Problem2153/Core.lean) | [`Kourovka.Problem2153.not_statement`](Kourovka/Problem2153/Final.lean) |
| [21.68](Kourovka/Problems/P21_68/README.md) | **Negative**, by a semiabelian group of order 2592 with an irreducible nonmonomial complex representation of degree 8 | [Lean statement](Kourovka/Problems/P21_68/Statement.lean) | [`Kourovka.P21_68.not_notebookStatement`](Kourovka/Problems/P21_68/Solution.lean) |
| [21.99](Kourovka/Problems/P21_99/README.md) | **Negative**, by a finite transitive action in which every element carrying one specified point to another fixes exactly one point | [Lean statement](Kourovka/Problems/P21_99/Statement.lean) | [`Kourovka.P21_99.not_notebookStatement`](Kourovka/Problems/P21_99/Solution.lean) |
| [21.106](Kourovka/Problems/P21_106/README.md) | **Negative**, by a parameter-free formula with two values generating an infinite subgroup in the residually finite integral Heisenberg group | [Lean statement](Kourovka/Problems/P21_106/Statement.lean) | [`Kourovka.P21_106.not_notebookStatement`](Kourovka/Problems/P21_106/Solution.lean) |

Every listed answer has a complete proof checked by Lean. The permitted
foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The [guarded audit](Audit.lean) checks the original catalogue endpoints;
16.68 has separate [complex](Kourovka/Problem1668/Complex/Audit.lean) and
[real](Kourovka/Problem1668/Real/Audit.lean) audits and a
[Lean/Comparator/Nanoda verification record](docs/nilradical-16.68/README.md);
21.53 has its separate [protected Lean/Nanoda verification](docs/nilradical-21.53/verification.json).
For 21.35, the complete conditional proof and its [Lean/Nanoda checks](docs/nilradical-21.35/verification.json)
retain exactly Thompson's minimal-simple classification and the stated
quasisimple coprime-commutator theorem as explicit parameters. Their published
proofs are not formalized here; this approved exception is visible at every
public endpoint. External computations do not stand in for proof terms.

## Check the proofs

Install [elan](https://github.com/leanprover/elan), then clone the repository
and run the build:

```sh
git clone https://github.com/alunik/kourovka-lean.git
cd kourovka-lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The [Lean toolchain](lean-toolchain) and [dependencies](lake-manifest.json)
are pinned. On a machine with 8 GB of RAM, use
`LEAN_NUM_THREADS=1 lake build`; CI uses this setting for the larger finite
checks. Each problem's README also gives a command to build its solution alone.

The normal build uses the committed Lean certificates. To reproduce their
generation separately, see the [certificate guide](scripts/README.md).
The [verification record](docs/verification.md) documents the recorded build,
axiom audit, and source hashes.

## Read a solution

Start with the problem README for the question, answer, and scope. Then read
`Statement.lean` for the exact quantifiers and `Solution.lean` for the final
theorem. Each `Proof/README.md` maps the supporting argument to its Lean modules.

```text
Kourovka/Problems/P21_03/       # Same entry points for every problem
├── README.md                 # Question, scope, formal statement, proof guide
├── Statement.lean            # Public question, independent of its proof
├── Solution.lean             # Public answer
└── Proof/
    ├── README.md             # Roadmap to supporting modules
    └── …                     # Lemmas and any kernel-checked certificates
```

[`Kourovka.lean`](Kourovka.lean) imports the original standard-layout solutions.
Problem 16.68 preserves its two independently verified projects in
`Kourovka/Problem1668/Complex` and `Kourovka/Problem1668/Real`; run each build
from its own directory, following the [entry's instructions](Kourovka/Problem1668/README.md#verification).
CI builds and audits both projects explicitly.
Problem 21.53 retains its independently reviewed, source-pinned module layout;
build its complete target with `lake build Kourovka.Problem2153.Final`.
Problem 21.35 likewise preserves its verified layout, as a self-contained
project in `Kourovka/Problem2135`; run its build from that directory. The
publication copied its source byte for byte and did not rerun Lean.
[`docs/`](docs/README.md) holds longer explanations and verification records;
[`scripts/`](scripts/README.md) holds repository checks and certificate generators.

## Contribute

Use the [contribution guide](CONTRIBUTING.md) and
[problem template](docs/problem-template.md) to add an entry with the same
structure. Check the catalogue, problem layout, audit coverage, and local
documentation links without installing Lean:

```sh
python3 scripts/check_repository.py
```

For mathematical provenance, human contributors, and material AI assistance,
see [credits](AUTHORS.md). Repository citation metadata is in
[`CITATION.cff`](CITATION.cff).
