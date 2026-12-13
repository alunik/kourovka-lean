# Weak centralizer closure from finite embeddings

[Kourovka Notebook · 6.1](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=19) · [Proof sketch](../../docs/walkthroughs/6.1.md) · [December collection](../../docs/nilradical-v2/round-4.md)

## Result and scope

**Finite test.** Identify a finite group H with its image in a finite group K. For each cyclic C ≤ H, including the trivial subgroup, and each abelian A ≤ H with C of prime index in A, require that some element of prime-power order in K have stabilizer exactly C under conjugation by A.

**Construction.** Take a nonempty directed system of finite groups and injective maps. From each stage require some transition, possibly the identity, passing the finite test. Its direct limit has every proper subgroup weakly C-closed, and every locally finite group with this property arises in this way.

**Isomorphism.** Give each of two groups a directed cover by finite subgroups. The groups are isomorphic exactly when the source stages embed into target stages compatibly on inclusions, with each target stage contained in the image of some source stage.

Lean proves the construction and its converse for arbitrary cardinalities, two equivalent finite tests, continuation from every finite group, and an isomorphism criterion for directed covers.

## Statement review

Antonov and Sesekin require each proper subgroup H to contain the double centralizer in G of every x in H. Lean includes the trivial subgroup and takes both centralizers in G. The main equivalence uses directed covers by finite subgroups. Two further theorems construct actual direct limits and realize every qualifying group as one.

- [`K61.kourovka_6_1`](K61/Theorem.lean#L14)
- [`K61.construct`](K61/Limit.lean#L34)
- [`K61.realize`](K61/Realize.lean#L28)
- [`K61.countable_path`](K61/Path.lean#L51)
- [`K61.finite_case`](K61/Classification.lean#L38)
- [`K61.bound`](K61/Bound.lean#L62)

The [human statement decision](acceptance.json) of 13 December 2026 concerns the main theorem, `K61.kourovka_6_1`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Gaschütz and Stonehewer–Zacher imposed ordinary closure on whole subgroups. Hodges treated cyclic subgroups in Hall’s universal group. Rzepecki and Sklinos–Song give results on finite tuples using homogeneity. The sources checked through 13 December 2026 yielded no earlier parametrization of the full class by finite embeddings.

See the [references](../../docs/walkthroughs/6.1.md#references) and the [scope of the search](../../docs/nilradical-v2/round-4.md#search-scope).

## Verification

Two recorded builds gave matching exports, the main statement passed comparison, and all six theorems passed the axiom audit, both Lean kernel checks and Nanoda. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem61
shasum -a 256 -c source.sha256
lake exe cache get
lake build K61
printf '%s\n' 'import K61' '#print axioms K61.kourovka_6_1' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — finite embedding criteria, construction, proof and formalization
- V. A. Antonov and N. F. Sesekin — problem proposers
- W. Gaschütz, S. E. Stonehewer and G. Zacher — ordinary centralizer closure for all subgroups
- W. Hodges and K. Hickin — centralizers in universal locally finite groups
- T. Rzepecki, R. Sklinos and S. Song — double centralizers of finite tuples under homogeneity hypotheses
- Lean and mathlib contributors — formal foundations
