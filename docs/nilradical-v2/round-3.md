# Nilradical v2.0.0 · 12 December 2026 · Third collection

These 14 independent Lean projects give results on questions in the [December Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf). Follow a problem number for its precise scope, a title for a mathematical sketch, or a declaration for the formal statement. See also the [first](README.md) and [second](round-2.md) collections.

| Problem | Proof sketch | Main theorem |
| --- | --- | --- |
| [5.5](../../Kourovka/Problem55/README.md) | [A group that cannot act faithfully on a finitely generated metabelian group](../walkthroughs/5.5.md) | [`K55.wehrfritz`](../../Kourovka/Problem55/K55.lean#L18) |
| [9.14](../../Kourovka/Problem914/README.md) | [Local finiteness of products of periodic abelian groups](../walkthroughs/9.14.md) | [`K914.kourovka_9_14`](../../Kourovka/Problem914/K914/Theorem.lean#L34) |
| [10.3](../../Kourovka/Problem103/README.md) | [A word criterion for minimal mixed varieties](../walkthroughs/10.3.md) | [`K103.kourovka_10_3`](../../Kourovka/Problem103/K103/Theorem.lean#L86) |
| [11.50](../../Kourovka/Problem1150/README.md) | [Isomorphisms between Mader’s pullback groups](../walkthroughs/11.50.md) | [`K1150.kourovka_11_50`](../../Kourovka/Problem1150/K1150/Endpoint.lean#L9) |
| [11.69](../../Kourovka/Problem1169/README.md) | [Reconstructing a permutation group from a pair stabilizer](../walkthroughs/11.69.md) | [`K1169.classification`](../../Kourovka/Problem1169/K1169.lean#L7) |
| [12.52](../../Kourovka/Problem1252/README.md) | [Free lattice-ordered groups of finite rank are Hopfian](../walkthroughs/12.52.md) | [`K1252.hopfian`](../../Kourovka/Problem1252/K1252.lean#L9) |
| [13.52](../../Kourovka/Problem1352/README.md) | [A bound of two on independent bases of strong Mal’cev conditions](../walkthroughs/13.52.md) | [`K1352.kourovka_13_52`](../../Kourovka/Problem1352/K1352/Theorem.lean#L27) |
| [16.16(a,b,c,d)](../../Kourovka/Problem1616/README.md) | [Left Engel elements need not form a subgroup in a bi-ordered group](../walkthroughs/16.16.md) | [`K1616.kourovka_16_16`](../../Kourovka/Problem1616/K1616/Theorem.lean#L15) |
| [18.10](../../Kourovka/Problem1810/README.md) | [The Wielandt property can fail for a Fitting formation](../walkthroughs/18.10.md) | [`K1810.answer`](../../Kourovka/Problem1810/K1810/Theorem.lean#L13) |
| [18.45](../../Kourovka/Problem1845/README.md) | [Derived length in p-groups of maximal class](../walkthroughs/18.45.md) | [`K1845.answer`](../../Kourovka/Problem1845/K1845/Theorem.lean#L32) |
| [20.4(b)](../../Kourovka/Problem204b/README.md) | [The cut condition can fail in a Sylow 3-subgroup](../walkthroughs/20.4b.md) | [`Cut.kourovka_20_4b`](../../Kourovka/Problem204b/Cut/Theorem.lean#L75) |
| [21.48](../../Kourovka/Problem2148/README.md) | [A homogeneous quasimorphism on a group without a free subgroup of rank two](../walkthroughs/21.48.md) | [`K2148.kourovka_21_48`](../../Kourovka/Problem2148/K2148/Solution.lean#L51) |
| [21.80](../../Kourovka/Problem2180/README.md) | [A finitely generated left-orderable group with two conjugacy classes](../walkthroughs/21.80.md) | [`K2180.answer`](../../Kourovka/Problem2180/K2180/Theorem.lean#L20) |
| [21.118](../../Kourovka/Problem21118/README.md) | [An obstruction to residually finite covers with amenable kernel](../walkthroughs/21.118.md) | [`K21118.kourovka_21_118`](../../Kourovka/Problem21118/K21118/Theorem.lean#L96) |

## Checking a proof

Each project has its own Lake configuration. The proof of 7.25(c) uses Lean 4.35.0 and the Small-Groups library. The other projects use Lean 4.36.0-rc1. Each package pins its dependencies. Use the commands in its README. The root build covers a different collection. The [proof revision](https://github.com/alunik/kourovka-lean/commit/cddd1590dcb0baae8061bdd512e913a94aab054f) preserves the reviewed files byte for byte. Each `source.sha256` also covers its toolchain and build configuration.

The verification summaries report the research runs. We reviewed those records and checked the source hashes for publication. Each main theorem has a recorded axiom audit. Consult the individual records for the exact checks on auxiliary results.

On 12 December 2026 the human statement verifier accepted the correspondence of the main statements with their specified scopes. The acceptance files bind that decision to the exact sources. They record the separate decision about the limited search wording. The mathematical notes are agent-generated exposition and have not been refereed.

## Search scope

We found no earlier complete solution in the sources checked through 12 December 2026. This observation concerns the new contribution identified in each record. Some special cases and ingredients were already known.

We checked the Notebook and its updates, searched by problem number and mathematical formulation, and compared the closest results with the required hypotheses and conclusions. We searched public GitHub code, repositories, commits, issues and pull requests, inspected candidate files, and checked preprint and deposit indexes including arXiv, Zenodo and DataCite. The proof sketches cite the closest sources we identified. Index coverage, search limits, inaccessible full texts, recent uploads and unpublished work limit any priority assessment.
