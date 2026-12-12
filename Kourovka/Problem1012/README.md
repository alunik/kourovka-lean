# Exponential growth after adjoining inverses

[Kourovka Notebook · 10.12](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=39) · [Proof sketch](../../docs/walkthroughs/10.12.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Existence.** There is a finitely generated cancellative semigroup S of subexponential growth such that its group of left quotients G = S⁻¹S has exponential growth.

**Quantitative bounds.** For one finite generating set A containing the identity, let s(n) count distinct positive products of length at most n. For each positive integer k there is a constant Cₖ with k log₂ s(n) ≤ 2n + Cₖ for all n. Allowing inverses gives at least 2ⁿ products of length at most 4n.

Lean proves the left-fraction property and the two counting bounds. The growth rates follow by taking roots. The written proof also shows that the fraction group contains a free subsemigroup on two generators.

## Statement review

One finite alphabet A of permutations generates a cancellative monoid S and a group G. The identity belongs to A, so S is generated as a semigroup and the powers of A count distinct products up to the indicated length. Lean represents every element of G as a⁻¹b with a and b in S. The upper and lower bounds use this same alphabet throughout.

- [`K1012.kourovka_10_12`](K1012/Theorem.lean#L24)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1012.kourovka_10_12`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Grigorchuk proved that polynomial growth passes to the group of quotients and restated the subexponential question in November 2026. Earlier estimates for spinal groups and permutational extensions motivate the construction. Here every nonnegative pair lies in the kernel of a later map, while one signed pair survives them all. The search through 12 December 2026 found no earlier separation in the sources checked.

See the [references](../../docs/walkthroughs/10.12.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded clean build, statement comparison, axiom audit, both Lean kernel replays and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1012
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1012
printf '%s\n' 'import K1012' '#print axioms K1012.kourovka_10_12' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, counting argument, proof and formalization
- R. I. Grigorchuk — problem proposer, left quotients and the polynomial-growth case
- L. Bartholdi, R. I. Grigorchuk and Z. Šunić — spinal groups and growth estimates
- L. Bartholdi and A. Erschler — varying word lengths and permutational extensions
- Lean and mathlib contributors — formal foundations
