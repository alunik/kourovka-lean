# Sparse orbit representatives for class transpositions

[Kourovka Notebook · 20.44](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=164) · [Proof sketch](../../docs/walkthroughs/20.44.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Counterexample.** There is a finite set of class transpositions of ℤ whose generated subgroup has infinitely many orbits. For every positive integer m and every sufficiently large n, any set T in [−n,n] meeting each orbit at most once satisfies m |T| ≤ n.

**Written estimate.** For the same construction, the number of orbits meeting any interval of N consecutive integers is O(log(N + 2)), uniformly in its location.

Lean proves that there are infinitely many orbits and gives the sublinear bound for finite partial transversals in symmetric intervals. This gives upper asymptotic density zero, including for either one-sided convention. The logarithmic estimate and its extension to translated intervals are written results.

## Statement review

The generators exchange two disjoint residue classes at the same integer parameter and fix the complement, as required by 17.57. The formal proof supplies a sequence of points in distinct orbits of the generated subgroup. Its counting bound is uniform over all partial transversals, so it applies in particular to each finite restriction of a full transversal.

- [`Kohl.kourovka_20_44`](Kohl.lean#L17)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Kohl.kourovka_20_44`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

The SauersML argument proves sparsity for a group of Kohl’s whose number of orbits depends on a finiteness question about the Collatz graph on ℤ. The present group has provably infinitely many orbits independently of Collatz. The sources checked yielded no earlier unconditional counterexample.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/20.44.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

Three recorded builds produced identical theorem exports, accepted by the Lean kernel checks, Nanoda and a restricted statement comparison with only the three standard axioms. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2044
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Kohl' '#print axioms Kohl.kourovka_20_44' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — counterexample, proof and formalization
- S. Kohl — problem proposer and class transposition group
- SauersML group-approximation project — prior partial results and cofactor obstruction
- Lean and mathlib contributors — formal foundations
