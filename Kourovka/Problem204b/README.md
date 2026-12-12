# The cut condition can fail in a Sylow 3-subgroup

[Kourovka Notebook · 20.4(b)](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=156) · [Proof sketch](../../docs/walkthroughs/20.4b.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Counterexample.** There is a finite cut group G with a Sylow 3-subgroup P that is not cut. In P an element w of order nine is conjugate to neither w⁴ nor w⁻⁴.

**Construction.** The group G has order 4·3¹⁷. It is a semidirect product of a group of nilpotency class two and order 3¹⁶ by A₄. The subgroup P has index four.

The negative answer concerns 20.4(b) alone. Lean proves the counterexample and separately computes the orders of G and P. Solubility follows in the written argument from the normal 3-subgroup and the quotient A₄.

## Statement review

The Notebook asks about conjugacy up to inversion for any two generators of the same cyclic subgroup. Lean uses equality of the subgroups of integer powers. It proves the condition in G and disproves it in P with conjugators restricted to P. A single such Sylow subgroup refutes the assertion.

- [`Cut.kourovka_20_4b`](Cut/Theorem.lean#L75)
- [`Cut.cardG`](Cut/Coordinates.lean#L34)
- [`Cut.cardRotations`](Cut/Theorem.lean#L31)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Cut.kourovka_20_4b`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Bächle, Caicedo, Jespers and Maheshwary showed that each 3-element in a cut group has the required conjugacies in some Sylow 3-subgroup containing it. They proved inheritance in several cases, including 3-solvable groups of 3-length at most one. Grittini covered odd order. Chahal and Maheshwary restated the general question. The search through 12 December 2026 found no earlier counterexample to part (b) in the sources checked.

See the [references](../../docs/walkthroughs/20.4b.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

Two recorded builds gave identical theorem exports, and statement comparison, the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem204b
shasum -a 256 -c source.sha256
lake exe cache get
lake build Cut
printf '%s\n' 'import Cut' '#print axioms Cut.kourovka_20_4b' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- A. Bächle — Notebook problem proposer
- A. Bächle, M. Caicedo, E. Jespers and S. Maheshwary — original question, local conjugacy criterion and positive cases
- N. Grittini — odd-order theorem
- S. Chahal and S. Maheshwary — survey of the Sylow subgroup question
- Lean and mathlib contributors — formal foundations
