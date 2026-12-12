# A quaternion action hidden in the Frattini subgroup

[Kourovka Notebook · 19.39](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=145) · [Proof sketch](../../docs/walkthroughs/19.39.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Counterexample.** There is a hereditary formation F of finite soluble groups such that every group outside F with all proper subgroups in F has prime order or is minimal nonsupersoluble, while F is not saturated.

**Witness.** A group X of order 50,000 lies outside F although X/Φ(X) belongs to F.

The formation consists of groups with prime divisors among 2 and 5 satisfying a restriction on conjugation actions. The critical-group assertion ranges over all finite groups.

## Statement review

Lean supplies one nonempty class closed under subgroups, images and finite products, which gives the required subdirect closure. Criticality tests every proper subgroup. Supersolubility is expressed by prime-order steps in every normal interval. The same class fails the Frattini quotient test for saturation.

- [`K1939.kourovka_19_39`](K1939/Theorem.lean#L41)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1939.kourovka_19_39`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Earlier saturation theorems with the Shemetkov condition require the composite-order critical groups to be minimal nonnilpotent. Kamornikov allows minimal nonsupersoluble groups. The group construction and the two matrix actions have precedents. The search through 12 December 2026 found no earlier use of this formation to settle the question.

See the [references](../../docs/walkthroughs/19.39.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded clean build, statement comparison, axiom audit and both Lean kernel replays passed, and Nanoda checked 67,018 declarations. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1939
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1939
printf '%s\n' 'import K1939' '#print axioms K1939.kourovka_19_39' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

The [Burnside port](BURNSIDE.md) credits Ian Klatzco and Rado Kirov and retains the [Apache 2.0 license](LICENSE-Burnside) and file notices.

## Credits

- Nilradical v2.0.0 — formation, critical-group argument, counterexample and formalization
- S. F. Kamornikov — problem proposer
- B. Huppert, K. Doerk and T. Hawkes — two-module group construction and its exposition
- A. Ballester-Bolinches and R. Esteban-Romero — earlier quaternion and dihedral examples
- I. Klatzco and R. Kirov — Lean sources adapted for Burnside’s two-prime theorem
- Lean and mathlib contributors — formal foundations
