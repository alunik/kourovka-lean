# An irredundant supplement to the elementary matrices

[Kourovka Notebook · 14.11](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=76) · [Proof sketch](../../docs/walkthroughs/14.11.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Minimal supplement.** For G = SL₂(ℚ[X,Y]) and E = E₂(ℚ[X,Y]) there is a set A with ⟨E, A⟩ = G such that ⟨E, A ∖ {a}⟩ is proper for every a ∈ A.

**Specialization.** The same A generates the entire kernel of evaluation at Y = 0. Every supplement to E is infinite.

The construction gives minimality under inclusion and the least possible cardinality. The written proof also explains how to enumerate the matrices effectively.

## Statement review

Lean uses the polynomial ring in Y over ℚ[X] and generates E from all upper and lower elementary transvections. One set A generates the specialization kernel and, together with E, the whole group. Failure after every single deletion excludes every proper subset. The formal theorem also rules out finite supplements.

- [`K1411.kourovka_14_11`](K1411.lean#L10)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1411.kourovka_14_11`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Krstić and McCool’s 1997 theorem already gives an infinite-rank free quotient killing all elementary matrices. Roman’kov records their matrix family. Růžička’s Lemma 1.4 pairs coefficients two and three in an abelian direct sum. Right cancellation adapts that argument to the specialization kernel while keeping every generator indispensable relative to E. The sources checked through 12 December 2026 yielded no earlier construction of this inclusion-minimal supplement.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/14.11.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds produced matching exports, and statement comparison, the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1411
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1411
printf '%s\n' 'import K1411' '#print axioms K1411.kourovka_14_11' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction of the relative generating set, proof and formalization
- Yu. I. Merzlyakov — problem proposer
- V. G. Bardakov — Notebook contributor
- S. Krstić and J. McCool — infinite-rank free quotient and matrix family
- V. Roman’kov — explicit account of the matrix family
- P. Růžička — paired generators in abelian direct sums
- H. Nagao — decomposition over a polynomial ring in one variable
- Lean and mathlib contributors — formal foundations
