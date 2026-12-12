# No algorithm for expressibility of group words

[Kourovka Notebook · 7.25(c)](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=24) · [Proof sketch](../../docs/walkthroughs/7.25c.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Undecidability.** No algorithm decides from a word A and a finite list of words B whether A is expressible in B on every group by substitution and the use of identities valid in that group.

**Fixed list.** For some fixed finite list of operations of arity at most four, the decision problem is already undecidable for target words in three variables.

Part (c) concerns expression of an individual word on every group. The expression may depend on the group.

## Statement review

Lean builds functions of three inputs from the projections and listed word operations. Equality of functions permits identities of the particular group throughout. The fixed-list theorem rules out a decision procedure even when only the target varies. Restricting a general decider to that list proves the second endpoint.

- [`K725.kourovka_7_25_c`](K725/Theorem.lean#L15)
- [`K725.fixed_list`](K725/Theorem.lean#L8)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K725.kourovka_7_25_c`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Kuznetsov gave the free-group reformulation in 1971. Earlier undecidability results for context-free subsets allow arbitrary grammars. Here every operation must be a group word and its inputs can be identified freely. The search through 12 December 2026 found no earlier solution of part (c). A forthcoming collection of Kuznetsov’s problems was available only in preview.

See the [references](../../docs/walkthroughs/7.25c.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Both recorded proof exports agreed, and the axiom audit, strict statement comparison, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem725c
shasum -a 256 -c source.sha256
lake exe cache get
lake build K725
printf '%s\n' 'import K725' '#print axioms K725.kourovka_7_25_c' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

The word-problem input is the [Small-Groups proof](https://github.com/32805433/Small-Groups/blob/4a302a9ce13b5aa39f1db413df511be39df4ef31/SmallPresentation/UndecidableSeed.lean). This package pins both that project and its compatible mathlib revision.

## Credits

- Nilradical v2.0.0 — reduction, proof and formalization
- A. V. Kuznetsov — problem proposer and free-group reformulation
- P. S. Novikov and W. W. Boone — undecidability of the word problem for finitely presented groups
- V. V. Borisov — construction underlying the imported presentation
- Q. Ren and Small-Groups contributors — Lean proof of the source undecidability theorem
- Lean and mathlib contributors — formal foundations
