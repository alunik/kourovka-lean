# An obstruction to residually finite covers with amenable kernel

[Kourovka Notebook · 21.118](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=197) · [Proof sketch](../../docs/walkthroughs/21.118.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Existence.** There is a group G for which no residually finite group H and amenable normal subgroup N of H satisfy H/N ≅ G.

**Stronger conclusion.** For the same G, every surjective homomorphism from a residually finite group onto G has a kernel containing a free subgroup of rank two.

Lean proves both assertions for the full symmetric group of an explicitly constructed set. The argument uses more than continuum many coordinate translations.

## Statement review

Thom asks for one group excluded from every quotient presentation of the stated kind. Lean fixes a single permutation group and allows the covering group to lie in any universe. It rules out a left-invariant finitely additive probability on all subsets of the kernel, the discrete amenability criterion.

- [`K21118.kourovka_21_118`](K21118/Theorem.lean#L96)
- [`K21118.free_kernel`](K21118/Theorem.lean#L42)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K21118.kourovka_21_118`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Kionke and Schesler construct infinite simple quotients of residually finite amenable groups and pose the universal form of Thom’s question. The Neumann–Neumann shift commutator appears in Bartholdi and Erschler’s account. The search through 12 December 2026 found no earlier example excluding every residually finite cover with amenable kernel in the sources checked.

See the [references](../../docs/walkthroughs/21.118.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

Two independent builds produced matching exports, and the recorded statement comparison, axiom audits, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem21118
shasum -a 256 -c source.sha256
lake exe cache get
lake build K21118
printf '%s\n' 'import K21118' '#print axioms K21118.kourovka_21_118' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- A. Thom — problem proposer
- E. Schesler — communication to the Notebook
- B. H. Neumann and H. Neumann — shift commutator in the wreath product construction
- S. Kionke and E. Schesler — earlier examples admitting such covers
- Left to Solve contributors — formulation of the invariant probability condition
- Lean and mathlib contributors — formal foundations
