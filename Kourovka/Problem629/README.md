# A finite automorphism group with no discrete realization

[Kourovka Notebook · 6.29](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=20) · [Proof sketch](../../docs/walkthroughs/6.29.md) · [December collection](../../docs/nilradical-v2/round-4.md)

## Result and scope

**Counterexample.** Let V be the plane over the field with seven elements and B the group of invertible linear maps of V with determinant 1 or −1. The group V ⋊ B is the full topological automorphism group of a compact Hausdorff group and cannot be the full automorphism group of any discrete group.

The example is compact, so it meets the local compactness requirement. The exclusion covers all abstract groups, including infinite ones of arbitrary cardinality. The order 32,928 follows by counting the two factors.

## Statement review

Lean constructs one compact Hausdorff group K, proves that the group of all continuous multiplicative self-equivalences of K is finite, and excludes an isomorphism with the full automorphism group of every abstract group H. The multiplication on self-equivalences is composition. Giving H the discrete topology makes all its automorphisms continuous in both directions.

- [`K629.kourovka_6_29`](K629/Theorem.lean#L76)

The [human statement decision](acceptance.json) of 13 December 2026 concerns the main theorem, `K629.kourovka_6_29`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Leary’s circle extension and Appleby’s projective extended Clifford group supply earlier descriptions of the groups involved. Robinson’s classification assumes a semisimple group of central automorphisms. If the inner automorphisms were precisely the translations, the central automorphism group would be elementary abelian of order 49, outside that case. The search through 13 December 2026 found no earlier solution of 6.29 in the sources checked.

See the [references](../../docs/walkthroughs/6.29.md#references) and the [scope of the search](../../docs/nilradical-v2/round-4.md#search-scope).

## Verification

The two verification builds produced identical exports, and the statement, composition law, axiom audit, Lean kernel replays and Nanoda checks passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem629
shasum -a 256 -c source.sha256
lake exe cache get
lake build K629
printf '%s\n' 'import K629' '#print axioms K629.kourovka_6_29' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — abstract obstruction, counterexample and formalization
- O. V. Mel’nikov — problem proposer
- I. J. Leary — earlier study of the compact group
- D. M. Appleby — structure of the projective extended Clifford group
- D. J. S. Robinson — earlier results on groups with prescribed automorphism group
- Lean and mathlib contributors — formal foundations
