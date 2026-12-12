# Two steps and an infinite chain of group topologies

[Kourovka Notebook · 14.5(c)](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=74) · [Proof sketch](../../docs/walkthroughs/14.5c.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Theorem.** There is a countably infinite group G with Hausdorff group topologies τ₀ < τ₁ < τ₂ such that no group topology lies strictly between consecutive terms. The open interval from τ₀ to τ₂ contains a strictly increasing sequence of Hausdorff group topologies.

The order is inclusion of open sets. The two covering relations hold in the full lattice of group topologies. The example uses affine transformations of the rational vector space of finitely supported sequences, each acting on a finite block of coordinates.

## Statement review

Problem 14.5(c) asks for a finite non-refinable chain and an infinite chain strictly between the same endpoints. Lean rules out any intermediate group topology at either finite step. Mathlib orders topologies by reverse inclusion, so the increasing sequence appears as a strictly antitone map from the natural numbers.

- [`Arnautov.kourovka_14_5c`](Arnautov/Notebook.lean#L32)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Arnautov.kourovka_14_5c`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Arnautov excluded nilpotent examples. His later construction produces an infinite chain after changing the endpoints by taking meets. Peng’s two chains with common endpoints are both infinite. The search through 12 December 2026 found no earlier example satisfying all the conditions of part (c). Some older sources were available only in abstract or through later references.

See the [references](../../docs/walkthroughs/14.5c.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

Three recorded builds gave matching theorem exports, and statement comparison, the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem145c
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Arnautov' '#print axioms Arnautov.kourovka_14_5c' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — affine construction, proof and formalization
- V. I. Arnautov — problem proposer and earlier results on chain lengths
- D. Peng — related theorems on the lattice of group topologies
- M. Megrelishvili — related stabiliser arguments for coarser topologies
- Lean and mathlib contributors — formal foundations
