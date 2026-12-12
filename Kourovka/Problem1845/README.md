# Derived length in p-groups of maximal class

[Kourovka Notebook · 18.45](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=130) · [Proof sketch](../../docs/walkthroughs/18.45.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Formal bound.** Let G be a finite p-group of maximal class. Write γ₁ = G and γᵢ₊₁ = [γᵢ, G]. If s counts the distinct subgroups γᵢ′ for i ≥ 2, including the trivial subgroup, then the derived length of G is at most 4(⌊log₂(s + 2)⌋ + 1) + 2.

**Written refinement.** The written proof gives the slightly sharper bound 4⌈log₂(s + 1)⌉ + 2 with the same convention for s.

Keller assumed that every irreducible character is induced from a linear character of a normal subgroup. The proof works for every finite p-group of maximal class.

## Statement review

Lean takes a group of order pⁿ and nilpotency class n − 1, counts the distinct derived subgroups starting at γ₂ and proves that the indicated derived term is trivial. Keller’s central series contains this entire tail. The bound is nondecreasing in the count, so the formal result applies directly to his question.

- [`K1845.answer`](K1845/Theorem.lean#L32)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1845.answer`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Keller, Ragan and Tims identified the count for their refined series with the number of character degrees in the normally monomial case. Their bound and Bonner and Wilson’s improvement are linear. Bonner’s logarithmic estimate also uses a gap parameter, which Slattery’s examples show can grow even with three degrees. The search through 12 December 2026 found no earlier uniform logarithmic bound in the count alone. The Bonner and Wilson estimate was checked against the indexed summary.

See the [references](../../docs/walkthroughs/18.45.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

The recorded clean build, statement comparison, three-axiom audit, both Lean kernel replays and Nanoda check passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1845
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1845
printf '%s\n' 'import K1845' '#print axioms K1845.answer' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — logarithmic bound, proof and formalization
- T. M. Keller — problem proposer
- T. M. Keller, D. Ragan and G. T. Tims — character-degree interpretation and earlier linear estimate
- T. Bonner and L. Wilson — improved linear estimate
- T. Bonner — logarithmic estimate with an additional gap parameter
- M. C. Slattery — maximal-class examples with large character-degree gaps
- R. Shepherd, A. Vera-López and G. A. Fernández-Alcober — commutator coefficients and their binomial expansion
- A. Caranti, S. Mattarei and M. F. Newman — two-step centralizers in graded Lie algebras of maximal class
- Lean and mathlib contributors — formal foundations
