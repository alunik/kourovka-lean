# Countably many dense pieces in a topological group

[Kourovka Notebook · 17.51](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=116) · [Proof sketch](../../docs/walkthroughs/17.51.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Dense partition.** Let G be a nondiscrete Hausdorff topological group with no countable open subgroup of exponent two. There is a map c from G to ℕ such that every fibre is dense.

**Two pieces.** Under the same hypotheses, there is a dense subset of G whose complement is also dense.

Both requested partitions are formalized for groups of arbitrary cardinality, using the Hausdorff convention of the proposers.

## Statement review

Lean excludes precisely a countable open subgroup on which every element squares to the identity. In a nondiscrete Hausdorff group such an open subgroup must be infinite. One colouring has a dense fibre for every natural number, so all the fibres are nonempty and form the requested infinite partition. A second theorem takes one fibre and its complement.

- [`K1751.kourovka_17_51`](Kourovka1751/Theorem.lean#L17)
- [`K1751.two_dense_pieces`](Kourovka1751/Theorem.lean#L37)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1751.kourovka_17_51`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Zelenyuk proved the countable case and Protasov the abelian case. Protasov’s Question 6 and an earlier question of Malykhin single out the case when every nonempty open set is uncountable. Nilradical’s 13.24 assumes only finitely many ultrafilters converge to the identity. Here the proof obtains finiteness separately for images of initial segments of each length. The sources checked through 12 December 2026 yielded no earlier general solution.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/17.51.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded build, joint statement comparison, axiom audit, both Lean kernel checks and Nanoda passed for the two conclusions. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1751
shasum -a 256 -c source.sha256
lake exe cache get
lake build Kourovka1751
printf '%s\n' 'import Kourovka1751' '#print axioms K1751.kourovka_17_51' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — general proof and formalization
- E. G. Zelenyuk — problem proposer, countable case and symmetry argument
- I. V. Protasov — problem proposer, abelian case and subgroup filtrations
- A. Illanes and E. K. van Douwen — finite-to-countable resolvability
- V. I. Malykhin — earlier question on uncountable dispersion character
- Nilradical v2.0.0 — normal forms and coding in the proof of 13.24
- Lean and mathlib contributors — formal foundations
