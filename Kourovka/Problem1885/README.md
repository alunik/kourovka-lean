# Rational intersections in solvable groups

[Kourovka Notebook · 18.85](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=135) · [Proof sketch](../../docs/walkthroughs/18.85.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Intersection theorem.** Let G be a finitely generated solvable group. If the intersection of any two rational subsets of G is rational, then G is virtually abelian.

**Roman’kov’s conjecture.** In particular, a finitely generated solvable group whose rational subsets form a Boolean algebra is virtually abelian.

Rational subsets are obtained from finite subsets by finitely many unions, setwise products and passages to the generated submonoid. The result covers the full implication for finitely generated solvable groups.

## Statement review

The Lean definition starts with finite sets and uses exactly the three rational operations in the question. The Boolean algebra hypothesis adds intersection and complement in G. The proof uses its intersection clause and produces a finite-index subgroup with commutative multiplication.

- [`Roman.kourovka_18_85`](Roman.lean#L16)
- [`Roman.virtually_abelian_of_intersections`](Roman.lean#L10)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Roman.kourovka_18_85`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

The Notebook credits Bazhenova with the metabelian, polycyclic and finite-rank cases. Voronina treated further cases, including an abelian normal subgroup with nilpotent quotient. Roman’kov also proved the result for solvable groups of type FP∞. The search through 12 December 2026 found no earlier proof for all finitely generated solvable groups.

See the [references](../../docs/walkthroughs/18.85.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

Both theorems passed the recorded Lean axiom audit, and matching exports of the Notebook theorem passed the ordinary and paranoid Lean kernels, Nanoda and statement comparison. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1885
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Roman' '#print axioms Roman.kourovka_18_85' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — general argument and formalization
- V. A. Roman’kov — problem proposer, earlier special cases and the use of progressions in conjugacy orbits
- G. A. Bazhenova — metabelian, polycyclic and finite-rank cases credited in the Notebook
- O. A. Voronina — earlier direct product and abelian-by-nilpotent cases
- M. Cadilhac, D. Chistikov and G. Zetzsche — related parity argument for Baumslag–Solitar groups
- YCor — periodic action lemma for finitely generated solvable groups
- Lean and mathlib contributors — formal foundations
