# Nilradical v2.0.0 · 13 December 2026 · Fourth collection

These 13 independent Lean projects give results on questions in the [December Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf). Follow a problem number for its precise scope, a title for a mathematical sketch, or a declaration for the formal statement. See also the [first](README.md), [second](round-2.md) and [third](round-3.md) collections.

| Problem | Proof sketch | Main theorem |
| --- | --- | --- |
| [2.28](../../Kourovka/Problem228/README.md) | [Embedding ordered groups in pro-orderable groups](../walkthroughs/2.28.md) | [`K228.answer`](../../Kourovka/Problem228/K228.lean#L18) |
| [4.19](../../Kourovka/Problem419/README.md) | [Isomorphic maximal locally soluble subgroups](../walkthroughs/4.19.md) | [`K419.kourovka_4_19`](../../Kourovka/Problem419/K419/Theorem.lean#L45) |
| [5.44](../../Kourovka/Problem544/README.md) | [A group variety with no irredundant join of irreducibles](../walkthroughs/5.44.md) | [`K544.answer`](../../Kourovka/Problem544/K544/Theorem.lean#L52) |
| [6.1](../../Kourovka/Problem61/README.md) | [Weak centralizer closure from finite embeddings](../walkthroughs/6.1.md) | [`K61.kourovka_6_1`](../../Kourovka/Problem61/K61/Theorem.lean#L14) |
| [6.29](../../Kourovka/Problem629/README.md) | [A finite automorphism group with no discrete realization](../walkthroughs/6.29.md) | [`K629.kourovka_6_29`](../../Kourovka/Problem629/K629/Theorem.lean#L76) |
| [8.62](../../Kourovka/Problem862/README.md) | [Compactness tested by normal closures](../walkthroughs/8.62.md) | [`K862.kourovka_8_62`](../../Kourovka/Problem862/K862/Theorem.lean#L14) |
| [9.57](../../Kourovka/Problem957/README.md) | [Three quotients test distributivity of subformations](../walkthroughs/9.57.md) | [`K957.skiba`](../../Kourovka/Problem957/K957/Theorem.lean#L125) |
| [12.6](../../Kourovka/Problem126/README.md) | [A permutable 7-subgroup and an automorphism of order three](../walkthroughs/12.6.md) | [`K126.busetto_negative`](../../Kourovka/Problem126/K126/Theorem.lean#L12) |
| [17.15](../../Kourovka/Problem1715/README.md) | [Generators for the stabilizer of an integer polynomial](../walkthroughs/17.15.md) | [`K1715.bardakov`](../../Kourovka/Problem1715/K1715/Answer.lean#L220) |
| [18.28](../../Kourovka/Problem1828/README.md) | [One generator for each nonempty subformation](../walkthroughs/18.28.md) | [`K1828.kourovka_18_28`](../../Kourovka/Problem1828/K1828/Theorem.lean#L75) |
| [18.29](../../Kourovka/Problem1829/README.md) | [Abnormal products force a formation](../walkthroughs/18.29.md) | [`K1829.kourovka_18_29`](../../Kourovka/Problem1829/K1829/Theorem.lean#L20) |
| [21.116](../../Kourovka/Problem21116/README.md) | [A branch group with nonzero bounded cohomology](../walkthroughs/21.116.md) | [`K21116.kourovka_21_116`](../../Kourovka/Problem21116/K21116/Theorem.lean#L70) |
| [21.122](../../Kourovka/Problem21122/README.md) | [Countably many fourth powers in a profinite group](../walkthroughs/21.122.md) | [`K21122.kourovka_21_122`](../../Kourovka/Problem21122/K21122/Theorem.lean#L135) |

## Checking a proof

Each project has its own Lake configuration. All projects use Lean 4.36.0-rc1. Each package pins its dependencies. Use the commands in its README. The root build covers a different collection. The [proof revision](https://github.com/alunik/kourovka-lean/commit/052b8f6d86626f152580e437ca15ba5ca5cd2004) preserves the reviewed files byte for byte. Each `source.sha256` also covers its toolchain and build configuration.

The verification summaries report the research runs. We reviewed those records and checked the source hashes for publication. Each main theorem has a recorded axiom audit. Consult the individual records for the exact checks on auxiliary results.

On 13 December 2026 the human statement verifier accepted the correspondence of the main statements with their specified scopes. The acceptance files bind that decision to the exact sources. They record the separate decision about the limited search wording. The mathematical notes are agent-generated exposition and have not been refereed.

## Search scope

We found no earlier complete solution to the stated contribution in the sources checked through 13 December 2026. This observation concerns the new contribution identified in each record. Some special cases and ingredients were already known.

We checked the Notebook and its updates, searched by problem number and mathematical formulation, and compared the closest results with the required hypotheses and conclusions. We searched public GitHub code, repositories, commits, issues and pull requests, inspected candidate files, and checked preprint and deposit indexes including arXiv, Zenodo and DataCite. The proof sketches cite the closest sources we identified. Index coverage, search limits, inaccessible full texts, recent uploads and unpublished work limit any priority assessment.
