# A metabelian group separating two product constructions

[Kourovka Notebook · 21.17](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=181) · [Proof sketch](../../docs/walkthroughs/21.17.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Counterexample.** There is a metabelian group G of order 625, a subgroup B ≤ G⁵ and a normal subgroup N of B such that B/N does not embed in any quotient of ∏ᵢ Sᵢ for any family of subgroups Sᵢ ≤ G.

**Operator inclusion.** For the singleton class M = {G}, the inclusion H(S(Pf(M))) ⊆ S(H(P(S(M)))) fails. Here Pf takes finite products and P takes unrestricted products.

The factor and section are finite. The exclusion allows arbitrary index sets, arbitrary subgroups in each coordinate and arbitrary quotient kernels. The order 625 follows from the four coordinates over the field of five elements.

## Statement review

Lean gives a group with abelian commutator subgroup and a quotient of a subgroup of a finite power. It rules out every injective homomorphism of that quotient into every surjective image of an unrestricted product of subgroups of the same group.

- [`Bergman.kourovka_21_17`](Bergman/Notebook.lean#L18)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Bergman.kourovka_21_17`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Bergman separated the two constructions for metabelian groups when both products were finite or both unrestricted. His mixed example used solvable groups. The search through 12 December 2026 found no earlier metabelian example for the mixed question. The 1989 comparison rests on the published abstract and Bergman’s later restatement.

See the [references](../../docs/walkthroughs/21.17.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded builds yielded matching exports, with both Lean kernel modes, Nanoda, statement comparison and the three-axiom audit passing. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2117
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Bergman' '#print axioms Bergman.kourovka_21_17' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — commutator obstruction, finite section and formalization
- G. M. Bergman — problem proposer and earlier results on metabelian and solvable groups
- P. M. Neumann — earlier separation of the unrestricted operators on groups
- Lean and mathlib contributors — formal foundations
