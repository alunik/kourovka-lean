# One normal generator for the IA subgroup

[Kourovka Notebook · 16.91](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=109) · [Proof sketch](../../docs/walkthroughs/16.91.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Normal generation.** Let F be a free group of infinite rank. Let I be the kernel of the action of Aut(F) on F/[F,F]. There is an element t of I whose normal closure in Aut(F) equals I.

**Two factors.** Fix a free basis of F. The same t can be chosen so that every h in I is a product of a conjugate of t and a conjugate of t⁻¹, using only permutations of that basis as conjugators.

The normal closure is algebraic in the full automorphism group. The conjugating permutations can depend on h. The generator t is fixed for the whole kernel.

## Statement review

Lean expresses the IA condition by equality in the abelianization for every word. It identifies the entire set of such automorphisms with the normal closure of one of them in Aut(F). The stronger theorem restricts both conjugators to permutations of the chosen free basis.

- [`IAG.kourovka_16_91`](IAG/Notebook.lean#L62)
- [`IAG.factorization`](IAG/Notebook.lean#L46)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `IAG.kourovka_16_91`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Tolstykh’s survey records the finite-rank result and asks the infinite-rank question. Generic automorphisms of the full group in countable rank give a precedent for the matching argument. Here the construction stays inside the kernel and permits arbitrary infinite rank. We found no earlier answer to this form in the sources checked.

See the [references](../../docs/walkthroughs/16.91.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded builds, statement comparisons, axiom audits and Lean and Nanoda proof replays passed for both theorems. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1691
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import IAG' '#print axioms IAG.kourovka_16_91' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and Lean formalization
- V. Tolstykh — problem proposer
- J. Nielsen and W. Magnus — finite-rank antecedents
- W. Hodges, I. Hodkinson, D. Lascar and S. Shelah — generic automorphisms
- R. M. Bryant and D. M. Evans — generic automorphisms of countably generated free groups
- Lean and mathlib contributors — formal foundations
