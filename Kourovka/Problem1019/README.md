# When adjoint normal subgroups are exactly the Lie ideals

[Kourovka Notebook · 10.19](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=40) · [Proof sketch](../../docs/walkthroughs/10.19.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**One element.** On an associative radical ring R put a ∘ b = a + b + ab. For each x let Cₓ be the component of 0 in the undirected graph joining a ∘ b to a ∘ x ∘ b for all a,b in R. Let Dₓ be the additive span of x and its iterated brackets with arbitrary elements of R, using [x,r] = xr − rx.

**Criterion.** The normal subgroups of (R, ∘) coincide as subsets of R with the Lie ideals if and only if Cₓ = Dₓ for every x and both tests hold for every x,y. The product xy must lie in Dₓ + Dᵧ. For z = x + y there must be u in Dₓ and v in Dᵧ with z = u + zu + v.

**Finite rings.** For finite R the equation for z can be omitted. For finite R of odd order, Cₓ = Dₓ for every x is sufficient on its own.

The general criterion allows rings of any cardinality and characteristic, with no unit required. Lean also proves the finite and odd-order reductions. The running time for rings given by tables is a written consequence.

## Statement review

Levchuk asks for equality of two families of subsets. Lean tests each subset of the same ring for normality under a ∘ b = a + b + ab and for additive subgroup closure with all brackets. It proves that these predicates agree everywhere exactly when the three ring conditions hold. Every element must have a two-sided inverse under ∘, the radical-ring hypothesis.

- [`Levchuk.kourovka_10_19`](Kourovka1019/Theorem.lean#L8)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Levchuk.kourovka_10_19`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Levchuk proved equality for strictly triangular matrices over K when products additively generate K. For the radical matrix family Rₙ(K,J) over a commutative ring with identity and n ≥ 2, Levchuk and Suleimanova proved that equality holds exactly when J = 0. The search through 12 December 2026 found no earlier criterion for all associative radical rings in the sources checked.

See the [references](../../docs/walkthroughs/10.19.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds gave matching exports for the general criterion, which passed statement comparison, the axiom audit, both Lean kernel replays and Nanoda. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1019
shasum -a 256 -c source.sha256
lake exe cache get
lake build Kourovka1019.Theorem
printf '%s\n' 'import Kourovka1019.Theorem' '#print axioms Levchuk.kourovka_10_19' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — general criterion, reductions, proof and formalization
- V. M. Levchuk — problem proposer and earlier results for triangular rings
- F. Kuzucuoğlu and V. M. Levchuk — comparison of normal subgroups and Lie ideals in matrix rings
- V. M. Levchuk and G. S. Suleimanova — characterization for the matrix rings Rₙ(K,J)
- A. I. Mal’cev — congruence generation by translations
- A. Caranti, F. Dalla Volta and M. Sala — the characteristic-two example used to illustrate the tests
- Lean and mathlib contributors — formal foundations
