# A nonminimal product of complete minimal groups

[Kourovka Notebook · 21.103](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=195) · [Proof sketch](../../docs/walkthroughs/21.103.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Factors.** There is a sequence of Hausdorff locally compact groups Gₙ, each complete for the two-sided uniformity and admitting no strictly coarser Hausdorff group topology.

**Product.** The full Cartesian product ∏ₙ Gₙ with its product topology admits a strictly coarser Hausdorff group topology.

A countable family suffices to disprove preservation for arbitrary products. The factors are locally compact and may differ. The separate written construction for powers of one group is outside the formal theorem.

## Statement review

Lean tests every proper filter using both left and right differences. Each factor admits no strictly coarser Hausdorff group topology. The final clause negates that same property for the full product with its usual topology, using the very same groups.

- [`ProdMin.kourovka_21_103`](ProdMin.lean#L12)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `ProdMin.kourovka_21_103`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Earlier positive results include finite products, products of centre-free minimal groups and products of complete minimal groups whose quotients by their centres are minimal. Dikranjan, He and Peng recorded the locally compact and general questions in 2024. The search through 12 December 2026 found no earlier general resolution.

See the [references](../../docs/walkthroughs/21.103.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded independent builds gave matching theorem exports, and both Lean kernel modes, Nanoda, statement comparison and the three-axiom audit passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem21103
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import ProdMin' '#print axioms ProdMin.kourovka_21_103' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — group construction, topology and formalization
- V. V. Uspenskii — problem proposer
- D. Peng — communication of the Notebook question
- M. Megrelishvili — product theorem for centre-free minimal groups
- D. Dikranjan, W. He, D. Peng, W. Xi and Z. Xiao — product criterion for groups with minimal central quotients
- S. Shelah and O. Spinas — strong colouring theorem and its use on finite supports
- S. Todorčević and A. Rinot — methods for the formal colouring proof
- Lean and mathlib contributors — formal foundations
