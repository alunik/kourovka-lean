# A hereditary radical that contains a square but misses its root

[Kourovka Notebook · 3.45](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=11) · [Proof sketch](../../docs/walkthroughs/3.45.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Counterexample.** There are a hereditary radical X, a torsion-free locally nilpotent group G and an element x of G with x² in X(G) and x outside X(G).

**Construction.** Take the union of the integral upper unitriangular groups of sizes 2, 4, 8, … under diagonal doubling. For a suitable X, the subgroup X(G) consists exactly of the matrices congruent to the identity modulo two.

Plotkin’s classes are closed under homomorphic images, normal subgroups and generation by arbitrary families of normal class members.

## Statement review

Lean constructs one group and one class, proves torsion-freeness and nilpotence of every finitely generated subgroup, and exhibits a missing square root. A separate theorem proves that the join defining the radical is the largest normal class member in any group.

- [`K345.notebook_3_45`](K345/Endpoint.lean#L15)
- [`K345.HereditaryRadical.radical_isGreatest`](K345/Radical.lean#L33)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K345.notebook_3_45`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

The diagonal system occurs in work of van den Berg and of Camillo, Kwak and Lee. Henriksson’s preprint on 3.49 uses a related test on images of subnormal subgroups. The search through 12 December 2026 found no earlier identification of this congruence subgroup as a hereditary radical. Some older literature was available only in bibliographic records.

See the [references](../../docs/walkthroughs/3.45.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds gave matching exports, and statement comparison, the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem345
shasum -a 256 -c source.sha256
lake exe cache get
lake build K345
printf '%s\n' 'import K345' '#print axioms K345.notebook_3_45' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — counterexample, proof and formalization
- B. I. Plotkin — problem proposer and definition of hereditary radicals
- J. E. van den Berg, V. Camillo, T. K. Kwak and Y. Lee — earlier diagonal constructions with triangular rings
- A. Henriksson — exclusion of subnormal images and induction on defect in work on 3.49
- Lean and mathlib contributors — formal foundations
