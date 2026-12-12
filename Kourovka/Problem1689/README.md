# Finite width for automorphisms of free groups of infinite rank

[Kourovka Notebook · 16.89](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=109) · [Proof sketch](../../docs/walkthroughs/16.89.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Bergman property.** Let F be a free group of infinite rank and let S generate Aut(F). There is an integer N such that every automorphism is a product of at most N members of S and their inverses.

The bound may depend on F and S. It works simultaneously for all automorphisms, and the rank can be any infinite cardinal.

## Statement review

The width convention in 16.88 allows inverses and a separate length bound for each generating set. In Lean the bound comes after the generating set and before the automorphism. The word is a finite list of signed generators whose product is exactly that automorphism.

- [`Bergman.kourovka_16_89`](Bergman.lean#L70)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Bergman.kourovka_16_89`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Bergman treated infinite symmetric groups. Tolstykh proved the result for countably generated free groups and for free nilpotent groups of arbitrary infinite rank. Henriksson’s preprint on 16.92 expresses uncountable-rank automorphisms as two commutators with shifts. The conjugators there may vary. We found no earlier proof of the unrestricted width bound in the sources checked.

See the [references](../../docs/walkthroughs/16.89.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded builds, statement comparison, axiom audit and Lean and Nanoda proof replays passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1689
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Bergman' '#print axioms Bergman.kourovka_16_89' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and Lean formalization
- G. M. Bergman — problem proposer and finite width for infinite symmetric groups
- V. Tolstykh — communicator, countable case and compression results
- R. M. Bryant and V. A. Roman’kov — compression of automorphisms
- A. Henriksson — related decomposition and shift argument in uncountable rank
- Lean and mathlib contributors — formal foundations
