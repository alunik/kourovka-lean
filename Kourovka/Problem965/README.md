# A nonperiodic product of two periodic subgroups

[Kourovka Notebook · 9.65](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=36) · [Proof sketch](../../docs/walkthroughs/9.65.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Counterexample.** There exist a locally soluble group G and periodic subgroups A and B such that G = AB and G contains an element of infinite order.

**Further properties.** The example is countable, A and B are locally finite, and each finitely generated subgroup of G has an abelian subgroup of finite index.

Lean proves the counterexample, including a factorization of every element. The written argument also records countability, local finiteness of the factors and the finite-index abelian subgroups.

## Statement review

Sysak asks whether G = AB forces periodicity when A and B are periodic and G is locally soluble. Lean requires solubility of every finitely generated subgroup, finite order for every element of each factor, and an actual expression g = ab for every g in G. An element of infinite order then disproves the proposed implication.

- [`K965.kourovka_9_65`](K965/Theorem.lean#L122)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K965.kourovka_9_65`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Amberg and Sysak recorded the locally soluble question after their results on radical groups. The proof of 16.38 in Results on problems from the Kourovka Notebook assumes a soluble ambient group. Earlier factorizations of topological full groups by Grigorchuk and Medynets allow nonsoluble finite subgroups. The search through 12 December 2026 found no earlier locally soluble counterexample in the sources checked.

See the [references](../../docs/walkthroughs/9.65.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded clean build, strict statement comparison, axiom audit, both Lean kernel replays and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem965
shasum -a 256 -c source.sha256
lake exe cache get
lake build K965
printf '%s\n' 'import K965' '#print axioms K965.kourovka_9_65' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- Ya. P. Sysak — problem proposer and earlier work with B. Amberg on periodic factors
- R. Grigorchuk and Z. Šunić — Hanoi Towers actions
- S. Godillon — dihedral action in the Chebyshev example
- L. Bartholdi and S. N. Sidki — layered closure
- F. Cavalieri, M. E. Garciarena and M. Noce — contraction estimates for spinal Hanoi groups
- J. Belk, J. Hyde and F. Matucci — localization of germs in finite germ extensions
- Lean and mathlib contributors — formal foundations
