# Three points suffice, but greedy bases grow without bound

[Kourovka Notebook · 13.31](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=70) · [Proof sketch](../../docs/walkthroughs/13.31.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Counterexample.** For every t, some finite primitive action has a triple with trivial pointwise stabilizer, has no such pair and admits a completed greedy run of length at least t.

**Consequence.** No function of the minimum base size bounds the lengths of all greedy bases of finite primitive groups.

Lean proves the family of counterexamples with minimum base size exactly three. The consequence follows by evaluating any proposed bound at three.

## Statement review

The formal statement quantifies over every requested length. Each witness is a subgroup of the permutations of a finite set, with transitivity and primitivity checked directly. A triple is a base and every pair has a nonidentity stabilizer. Each greedy choice lies in a largest orbit of size greater than one, and the run ends with the trivial group.

- [`K131.kourovka_13_31`](K131/Theorem.lean#L6)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K131.kourovka_13_31`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Blaha’s lower examples were intransitive. Brenner, del Valle and Roney-Dougal used a surviving coordinate action in one soluble primitive group. Bailey and Cameron gave the ordinary product-action base criterion. Choosing the number of rows from the orbit sizes permits repeated increases in greedy length while preserving a base of size three. The search through 12 December 2026 found no earlier unbounded primitive family in the sources checked.

See the [references](../../docs/walkthroughs/13.31.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded clean build, frozen statement comparison, axiom audit, both Lean kernel checks and Nanoda check passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1331
shasum -a 256 -c source.sha256
lake exe cache get
lake build K131
printf '%s\n' 'import K131' '#print axioms K131.kourovka_13_31' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- P. J. Cameron — problem proposer and the stronger question about a bound by any function
- K. D. Blaha — analysis of greedy approximation and intransitive lower bounds
- S. Brenner, C. del Valle and C. M. Roney-Dougal — earlier primitive example using coordinate orbits
- R. F. Bailey and P. J. Cameron — base criterion for product actions
- H. M. Finucan and N. Elezović — earlier work on multinomial modes
- Lean and mathlib contributors — formal foundations
