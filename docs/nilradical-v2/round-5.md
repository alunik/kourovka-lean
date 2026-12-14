# Nilradical v2.0.0 · 14 December 2026 · Fifth collection

These 15 independent Lean projects give results on questions in the [December Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf). Follow a problem number for its precise scope, a title for a mathematical sketch, or a declaration for the formal statement. See also the [first](README.md), [second](round-2.md), [third](round-3.md) and [fourth](round-4.md) collections.

| Problem | Proof sketch | Main theorem |
| --- | --- | --- |
| [2.25(a)](../../Kourovka/Problem225a/README.md) | [Groups with finitely many bi-orders](../walkthroughs/2.25a.md) | [`K225.kourovka_2_25a`](../../Kourovka/Problem225a/K225/Theorem.lean#L59) |
| [3.48](../../Kourovka/Problem348/README.md) | [Indecomposable hereditary radicals of groups](../walkthroughs/3.48.md) | [`K348.classification`](../../Kourovka/Problem348/K348/Theorem.lean#L12) |
| [5.16](../../Kourovka/Problem516/README.md) | [A countable locally linear group outside all finitely presented groups](../walkthroughs/5.16.md) | [`K516.kourovka_5_16`](../../Kourovka/Problem516/K516/Theorem.lean#L16) |
| [6.2](../../Kourovka/Problem62/README.md) | [When centralizers form a sublattice](../walkthroughs/6.2.md) | [`K62.kourovka_6_2`](../../Kourovka/Problem62/K62/Theorem.lean#L17) |
| [7.39(a,b)](../../Kourovka/Problem739/README.md) | [An arithmetic test for Mennicke’s presentation](../walkthroughs/7.39.md) | [`K739.exact_result`](../../Kourovka/Problem739/K739/Exact.lean#L8) |
| [8.14(b)](../../Kourovka/Problem814b/README.md) | [A characteristic subgroup in an existentially closed torsion-free locally nilpotent group](../walkthroughs/8.14b.md) | [`K814.kourovka_8_14b`](../../Kourovka/Problem814b/K814.lean#L20) |
| [9.44](../../Kourovka/Problem944/README.md) | [Layer compactness and finite product sets](../walkthroughs/9.44.md) | [`K944.kourovka_9_44`](../../Kourovka/Problem944/K944/Theorem.lean#L210) |
| [12.23](../../Kourovka/Problem1223/README.md) | [A recurrence and a lower bound for the permutability index of Sₙ](../walkthroughs/12.23.md) | [`K1223.kourovka_12_23`](../../Kourovka/Problem1223/K1223/Theorem.lean#L83) |
| [12.34](../../Kourovka/Problem1234/README.md) | [Kazarin’s character degree inequality via abelian extensions](../walkthroughs/12.34.md) | [`Kazarin.kourovka_12_34`](../../Kourovka/Problem1234/K1234/Theorem.lean#L28) |
| [12.54](../../Kourovka/Problem1254/README.md) | [A normal-valued ℓ-group with no abelian realization of its convex-subgroup lattice](../walkthroughs/12.54.md) | [`K1254.kourovka_12_54`](../../Kourovka/Problem1254/K1254/Theorem.lean#L9) |
| [13.41](../../Kourovka/Problem1341/README.md) | [Undecidability for groups acting freely on Λ-trees](../walkthroughs/13.41.md) | [`K1341.kourovka1341`](../../Kourovka/Problem1341/K1341/Theorem.lean#L38) |
| [14.17](../../Kourovka/Problem1417/README.md) | [Short positive relations for the Magnus kernel](../walkthroughs/14.17.md) | [`K1417.kourovka_14_17`](../../Kourovka/Problem1417/K1417/Theorem.lean#L31) |
| [15.104](../../Kourovka/Problem15104/README.md) | [Two word values whose product has infinite order](../walkthroughs/15.104.md) | [`K15104.kourovka_15_104`](../../Kourovka/Problem15104/K15104/Theorem.lean#L11) |
| [17.45(c)](../../Kourovka/Problem1745c/README.md) | [A Hall subgroup with a Sylow tower that fails strong pronormality](../walkthroughs/17.45c.md) | [`K1745.kourovka_17_45c`](../../Kourovka/Problem1745c/K1745/Theorem.lean#L13) |
| [20.111](../../Kourovka/Problem20111/README.md) | [A self-similar action of the two-variable Nottingham group](../walkthroughs/20.111.md) | [`K20111.kourovka_20_111`](../../Kourovka/Problem20111/K20111/Theorem.lean#L14) |

## Checking a proof

Each project has its own Lake configuration. All projects use Lean 4.36.0-rc1. Each package pins its dependencies. Use the commands in its README. The root build covers a different collection. The [proof revision](https://github.com/alunik/kourovka-lean/commit/a46e19a0c3c2b6f007b5635072a08af9f70796c5) preserves the reviewed files byte for byte. Each `source.sha256` also covers its toolchain and build configuration.

The verification summaries report the research runs. We reviewed those records and checked the source hashes for publication. Each main theorem has a recorded axiom audit. Consult the individual records for the exact checks on auxiliary results.

On 14 December 2026 the human statement verifier accepted the correspondence of the main statements with their specified scopes. The acceptance files bind that decision to the exact sources. They record the separate decision about the limited search wording. The mathematical notes are agent-generated exposition and have not been refereed.

## Search scope

We found no earlier complete solution to the stated contribution in the sources checked through 14 December 2026. This observation concerns the new contribution identified in each record. For 7.39 this assessment concerns the explicit determinant, for 12.23 the modular lower bound, and for 14.17 the simultaneous strengthening of the presentation. The individual records credit earlier results and methods.

We checked the Notebook and its updates, searched by problem number and mathematical formulation, and compared the closest results with the required hypotheses and conclusions. We searched public GitHub code, repositories, commits, issues and pull requests, inspected candidate files, and checked preprint and deposit indexes including arXiv, Zenodo and DataCite. The proof sketches cite the closest sources we identified. Index coverage, search limits, inaccessible full texts, recent uploads and unpublished work limit any priority assessment.
