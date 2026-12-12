# Finitely many ultrafilters at the identity

[Kourovka Notebook · 13.24](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=70) · [Proof sketch](../../docs/walkthroughs/13.24.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Open subgroup theorem.** Let G be a nondiscrete Hausdorff topological group. If only finitely many ultrafilters on G converge to 1, there is a countably infinite open subgroup H of G such that x² = 1 for every x ∈ H.

The theorem uses Zelenyuk’s Hausdorff convention and allows arbitrary cardinality and noncommutative groups.

## Statement review

Lean follows the Hausdorff convention stated on the first page of Zelenyuk’s 1997 paper. It counts every ultrafilter containing the identity neighbourhoods, including the principal one at 1. One subgroup is proved open in G, countable and infinite, with every element squaring to 1. Its exponent is therefore exactly two. Without separation the indiscrete cyclic group of order three would be a counterexample.

- [`K1324.kourovka_13_24`](Kourovka1324/Theorem.lean#L20)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1324.kourovka_13_24`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Zelenyuk’s 1996 support argument and his 1997 Corollary 2 cover the Boolean reduction and the countable and abelian cases. His later work on almost maximal topologies distinguishes group topologies from merely left invariant ones. The search through 12 December 2026 found no earlier proof in the full Hausdorff setting.

See the [references](../../docs/walkthroughs/13.24.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded builds produced matching proof exports, and statement comparison, the three-axiom audit, Lean kernel replay and Nanoda all passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1324
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Kourovka1324' '#print axioms K1324.kourovka_13_24' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — general proof, cardinal induction and formalization
- E. G. Zelenyuk — problem proposer, countable and abelian cases, support colouring and word coding
- Lean and mathlib contributors — formal foundations
