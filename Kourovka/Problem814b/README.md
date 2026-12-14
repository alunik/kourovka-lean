# A characteristic subgroup in an existentially closed torsion-free locally nilpotent group

[Kourovka Notebook · 8.14(b)](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=28) · [Proof sketch](../../docs/walkthroughs/8.14b.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**Counterexample to 8.14(b) for LN⁺.** There is a torsion-free group G in which every finitely generated subgroup is nilpotent, G is existentially closed in this class, and some subgroup N with 1 ≠ N ≠ G is invariant under every automorphism of G.

**Existential closure.** Every finite system of group equations and inequations with coefficients from G that has a solution in a torsion-free locally nilpotent overgroup already has a solution in G.

This answers the LN⁺ case of part (b). The three locally soluble alternatives and the archived part (a) on locally finite p-groups are outside this result.

## Statement review

Lean quantifies over all embeddings into torsion-free locally nilpotent groups. It treats equations and inequations together, with arbitrary finite tuples of parameters and variables. The same group has a subgroup distinct from both the identity subgroup and the whole group, invariant under all automorphisms. The proof supplies the amalgamation theorem it uses.

- [`K814.kourovka_8_14b`](K814.lean#L20)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K814.kourovka_8_14b`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Maier and Leinen developed the amalgamation and extension results. Leinen also described uncountable closed groups with different orders of their rank-one factors. The argument here makes two elements of one group distinguishable by the number of levels above them. Thomas’s locally finite examples concern periodic groups. The sources checked through 14 December 2026 yielded no earlier counterexample for LN⁺.

See the [references](../../docs/walkthroughs/8.14b.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean build, statement and definition comparison, axiom audit, default and paranoid Lean kernel replays and Nanoda check passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem814b
shasum -a 256 -c source.sha256
lake exe cache get
lake build K814
printf '%s\n' 'import K814' '#print axioms K814.kourovka_8_14b' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — counterexample, proof and formalization
- O. H. Kegel — problem proposer
- B. J. Maier — amalgamation of torsion-free nilpotent groups and countable locally described structures
- F. Leinen — isolated rank-one series, countable closed groups and earlier uncountable constructions
- S. Thomas — counterexamples in related locally finite classes
- Lean and mathlib contributors — formal foundations
