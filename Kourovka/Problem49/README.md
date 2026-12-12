# An automorphism tower with no repeated positive stage

[Kourovka Notebook · 4.9](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=12) · [Proof sketch](../../docs/walkthroughs/4.9.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Counterexample.** There is a finitely generated torsion-free nilpotent group G such that Autⁱ(G) and Autʲ(G) are nonisomorphic as abstract groups whenever i and j are distinct positive integers.

**Distinguishing invariant.** In the written construction, the largest nilpotent normal subgroup of Autʲ(G) has abelianization with torsion subgroup of order 2ʲ⁻¹.

The group is a scaled integral lattice of nilpotency class three. Lean proves pairwise nonisomorphism of all positive finite stages.

## Statement review

Lean starts with one finitely generated torsion-free nilpotent group and takes the full group of multiplicative self-equivalences at every successor stage. It rules out every abstract isomorphism between distinct positive stages by proving that each stage determines its commutator coefficient.

- [`K49.kourovka_4_9_negative`](K49/End.lean#L55)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K49.kourovka_4_9_negative`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Haller’s family contains the starting lattice. Lutowski and Szczepański study integral cocycles for finite holonomy. The infinite dihedral example in Thomas’s account has successive embeddings of index two with the same abstract group at each finite stage. Kassabov’s thesis concerns free nilpotent groups. The search through 12 December 2026 found no earlier example answering Baumslag’s question.

See the [references](../../docs/walkthroughs/4.9.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded builds gave matching proof exports, and comparison of the recursive tower and theorem, the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem49
shasum -a 256 -c source.sha256
lake exe cache get
lake build K49
printf '%s\n' 'import K49' '#print axioms K49.kourovka_4_9_negative' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — counterexample, proof and formalization
- G. Baumslag — problem proposer
- S. Haller — explicit family of nilpotent lattices
- R. Lutowski and A. Szczepański — earlier cocycle calculation for crystallographic groups
- Lean and mathlib contributors — formal foundations
