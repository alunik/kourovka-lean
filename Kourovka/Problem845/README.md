# When two residual properties pass to the intersection

[Kourovka Notebook · 8.45](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=30) · [Proof sketch](../../docs/walkthroughs/8.45.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Pair criterion.** Start with any set R of words on any alphabet. For C equal to X or Y, add a word if every test into C killing all words already present also kills that word. Take the least set closed under both rules. The implication holds for every group exactly when this set contains every letter killed by all tests into X ∩ Y that kill R.

**Hereditary classes.** For surjective tests, let X be closed under isomorphisms and subgroups and contain the trivial group. Then X works with every partner if and only if it works with each single isomorphism class, equivalently if and only if X is closed under arbitrary direct products and homomorphic images.

The pair criterion applies both to surjective tests and to arbitrary homomorphisms, using one convention throughout. The hereditary theorem uses surjections.

## Statement review

The question asks when residuality for X and for Y implies residuality for X ∩ Y. Lean characterizes pairs for which this holds for every group. The word test uses arbitrary alphabets and sets of relations. The second theorem proves the closure conditions that characterize varieties by Birkhoff’s theorem.

- [`Merzlyakov.kourovka_8_45`](Merzlyakov/Word.lean#L131)
- [`Merzlyakov.hereditary_iff`](Merzlyakov/Hereditary.lean#L131)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Merzlyakov.kourovka_8_45`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

The word test applies established results on subdirect products and closure systems. The search through 12 December 2026 found no earlier statement in the sources checked that testing each single isomorphism class forces both closure conditions for a hereditary class.

See the [references](../../docs/walkthroughs/8.45.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds produced matching exports of both theorems, and statement comparison, axiom audits, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem845
shasum -a 256 -c source.sha256
lake exe cache get
lake build Merzlyakov
printf '%s\n' 'import Merzlyakov' '#print axioms Merzlyakov.kourovka_8_45' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — criterion, hereditary classification and formalization
- Yu. I. Merzlyakov — problem proposer
- V. A. Gorbunov, V. I. Tumanov and M. M. Stronkowski — earlier characterizations of classes closed under subdirect products
- G. Birkhoff — variety theorem
- Lean and mathlib contributors — formal foundations
