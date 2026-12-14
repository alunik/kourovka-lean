# Layer compactness and finite product sets

[Kourovka Notebook · 9.44](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=35) · [Proof sketch](../../docs/walkthroughs/9.44.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**Layer compactness.** For each positive integer n and compact set C in G, the set of all x in G with xⁿ in C is compact.

**Equivalent growth criterion.** Call a set K-separated if a b⁻¹ lies outside K for every ordered pair of distinct members a, b. For each integer r ≥ 2 and each compact set K in G, there is a compact set L such that whenever A is an L-separated set of r elements containing 1, the product set AA contains a K-separated set of r + 1 elements.

The equivalence holds for every Hausdorff topological group, including all locally compact locally soluble groups. The elements of A need not commute.

## Statement review

Poletskikh asks for a description among locally compact locally soluble groups. Lean proves an equivalence in the wider Hausdorff setting. It takes the full inverse image of each compact set under each positive power map and fixes the input separation before choosing the finite set.

- [`K944.kourovka_9_44`](K944/Theorem.lean#L210)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K944.kourovka_9_44`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Poletskikh reduced the nilpotent case to the periodic part in 1975 and gave a soluble example where this fails. In the discrete case layer compactness is the weak cancellation law studied by Bonatto, Dikranjan and Toller. Classical bounds on the number of distinct products do not control separation for arbitrary compact sets. The sources checked through 14 December 2026 yielded no earlier statement of this equivalence.

See the [references](../../docs/walkthroughs/9.44.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean build, comparison with the frozen statement, axiom audit, both Lean kernel checks and Nanoda check passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem944
shasum -a 256 -c source.sha256
lake exe cache get
lake build K944
printf '%s\n' 'import K944' '#print axioms K944.kourovka_9_44' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — product set criterion, proof and formalization
- V. M. Poletskikh — problem proposer, nilpotent case and soluble counterexample to the periodic part criterion
- V. S. Charin and V. M. Poletskikh — definition and earlier results for locally nilpotent topological p-groups
- M. Bonatto, D. Dikranjan and D. Toller — related results on finite fibres of power maps in discrete groups
- Lean and mathlib contributors — formal foundations
