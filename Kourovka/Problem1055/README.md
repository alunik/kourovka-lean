# Endo-slender abelian p-groups and two induced actions

[Kourovka Notebook · 10.55](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=44) · [Proof sketch](../../docs/walkthroughs/10.55.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**The two actions.** Fix a prime p and an abelian p-group A. Let E = End(A), V = A[p] and W = A/pA. Write S and T for the images of E on V and W. Let V₀ consist of the elements of V killed by every endomorphism with image in pA. Each member of T acts on V₀ by any lift to E.

**Criterion.** A is slender as a left E-module if and only if there is no separated complete descending chain of nonzero S-invariant subspaces of V and the matrix test holds for both (S,V) and (T,V₀).

**Chain condition.** A descending chain Bₙ is separated when its intersection is zero. It is complete when for every choice bₙ ∈ Bₙ there are zₙ ∈ Bₙ with zₙ = bₙ + zₙ₊₁ for all n.

**Matrix test.** For (R,M) there must be a row-finite matrix L over R with column set X, a distinguished d ∈ X and X-indexed vectors sₙ over R. On X-indexed families in M the matrix must have zero kernel. Every sₙ(d) must equal 1 and each row of Lsₙ must eventually vanish in R.

All abelian p-groups are covered, including divisible groups and groups of arbitrary cardinality. The criterion uses potentially infinite matrices and the induced action of T on V₀. It gives no algorithm from Ulm invariants.

## Statement review

Lean takes each element to be killed by some power of the prime p. It tests arbitrary additive maps from the countable product of E that commute with left composition, requiring each map to vanish on a whole tail. The formal conclusion is precisely the chain and two matrix conditions. The shorter formulation using slenderness of V over S and V₀ over T is a written equivalence.

- [`Mader.kourovka_10_55`](Mader/Notebook.lean#L12)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Mader.kourovka_10_55`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Mader treated totally projective groups. Keef’s criterion for unbounded reduced groups retains a slenderness test on the infinite-height subgroup over the original ring. Dimitrić already separated the filtration and reduced-product obstructions. The search found no earlier formulation combining these two induced actions. Access to Keef’s and Mader’s full texts was limited.

See the [references](../../docs/walkthroughs/10.55.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

Three recorded builds gave matching proof exports, with Lean and Nanoda replay, an axiom audit and comparison of the theorem and its definitions. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1055
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Mader' '#print axioms Mader.kourovka_10_55' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — reduction, proof and Lean formalization
- A. Mader — problem proposer and earlier classification of totally projective p-groups
- S. V. Rychkov — communication of the problem
- M. Huber, K. Eda and P. Keef — earlier results on endo-slenderness
- R. Dimitrić — general characterization of slender modules
- R. El Bashir and T. Kepka — published formulation of the general criterion
- H. Whitney — divisibility of homomorphisms
- Lean and mathlib contributors — formal foundations
