# Short positive relations for the Magnus kernel

[Kourovka Notebook · 14.17](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=76) · [Proof sketch](../../docs/walkthroughs/14.17.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**Generators.** Let F be free of finite rank n ≥ 3 and K the subgroup of Aut(F) acting trivially on F/F″. There are two explicit substitutions Aᵢ and Bᵢ in K for each i ≥ 0. Every element of K is a finite product of these letters without using inverses.

**Defining relations.** Impose w = 1 for every word w of at most 30 letters whose composite fixes each free generator. These relations present K even as a monoid.

**Indispensable letters.** For each letter there is a homomorphism from K to a cyclic group of order 2 or 3 that kills every other letter and detects this one. Thus no letter belongs to the normal closure in K of all the others.

The bound counts occurrences of letters. Their indices and the lengths of the underlying substitutions can be arbitrarily large. The same bound works in all the stated ranks.

## Statement review

Bardakov asks for generators and defining relations of the full subgroup IMA(Fₙ). Lean tests every word modulo the second derived subgroup and uses rank n + 3 for arbitrary natural n. It proves that positive words reach the entire subgroup and that every monoid satisfying the short relations respects all equalities between these words.

- [`K1417.kourovka_14_17`](K1417/Theorem.lean#L31)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K1417.kourovka_14_17`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Reidemeister–Schreier rewriting applied to Nielsen’s presentation already gives a subgroup presentation. Satoh identified this kernel using Bachmuth’s work and proved that no finite generating set exists. The sources checked through 14 December 2026 yielded no earlier presentation for this kernel combining individual cyclic witnesses for the generators with uniformly bounded positive monoid relations.

See the [references](../../docs/walkthroughs/14.17.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean build, frozen statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1417
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1417
printf '%s\n' 'import K1417' '#print axioms K1417.kourovka_14_17' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- V. G. Bardakov — problem proposer
- J. Nielsen, K. Reidemeister and O. Schreier — ambient presentation and classical subgroup presentations
- S. Bachmuth and T. Satoh — identification of the kernel
- T. Satoh — transvections and proof of infinite generation
- T. Church and B. Farb — Johnson homomorphisms on covers
- P. Růžička — coprime pairs for minimal generating sets of abelian groups
- Lean and mathlib contributors — formal foundations
