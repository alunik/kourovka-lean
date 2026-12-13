# Isomorphic maximal locally soluble subgroups

[Kourovka Notebook · 4.19](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=12) · [Proof sketch](../../docs/walkthroughs/4.19.md) · [December collection](../../docs/nilradical-v2/round-4.md)

## Result and scope

**Direct factors.** For each locally finite Q there is a locally finite, locally soluble R such that Q × R is locally finite and every maximal locally soluble subgroup of Q × R is isomorphic to R.

**Counterexample.** A countably infinite residually finite, locally finite group can fail to be locally soluble even when all its maximal locally soluble subgroups are isomorphic.

**Conjugacy.** If all maximal locally soluble subgroups of a locally finite group are conjugate, every finite quotient is soluble. For residually finite locally finite groups, conjugacy is equivalent to local solubility.

The construction answers Baer’s isomorphism alternative. For conjugacy, the classification applies to residually finite locally finite groups.

## Statement review

Baer asks about conjugacy or, more generally, abstract isomorphism. Lean uses inclusion among all locally soluble subgroups for maximality and proves that such maximal subgroups exist. A single factor R works for every maximal locally soluble subgroup of Q × R. The countable example satisfies the isomorphism condition and fails the conjugacy condition.

- [`K419.kourovka_4_19`](K419/Theorem.lean#L45)

The [human statement decision](acceptance.json) of 13 December 2026 concerns the main theorem, `K419.kourovka_4_19`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Stadnicki’s shift adds a copy of a finite group to a restricted direct product. Guo and Revin give a finite product rule for maximal subgroups relative to a class. Foguel and Ragland arrange a cover by selected isomorphic subgroups. The search through 13 December 2026 found no earlier use of this construction to control every maximal locally soluble subgroup in Baer’s question.

See the [references](../../docs/walkthroughs/4.19.md#references) and the [scope of the search](../../docs/nilradical-v2/round-4.md#search-scope).

## Verification

The recorded build, comparison of the statement and its five predicates, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem419
shasum -a 256 -c source.sha256
lake exe cache get
lake build K419
printf '%s\n' 'import K419' '#print axioms K419.kourovka_4_19' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction for Baer’s question, proof and formalization
- R. Baer — problem proposer and finite comparison
- S. Stadnicki — earlier finite-support shift for repeated group factors
- W. Guo and D. O. Revin — finite product rule for subgroups maximal in a class
- T. S. Foguel and M. F. Ragland — earlier direct factor construction for covers by isomorphic abelian subgroups
- G. Cutolo, H. Smith and J. Wiegold — conjugacy covers and their images in quotients
- Lean and mathlib contributors — formal foundations
