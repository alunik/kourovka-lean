# Three quotients test distributivity of subformations

[Kourovka Notebook · 9.57](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=36) · [Proof sketch](../../docs/walkthroughs/9.57.md) · [December collection](../../docs/nilradical-v2/round-4.md)

## Result and scope

**Groups to test.** In each member H of the formation, take three distinct minimal normal subgroups A, B, C such that AB = AC = BC and this product meets every nontrivial normal subgroup of H nontrivially. Write X₁ = H/A, X₂ = H/B and X₃ = H/C.

**Criterion.** The lattice is distributive if and only if every such triple admits a finite group E mapping onto H with the following property. Each nonidentity element of E has nonidentity image in some quotient U of E that is both a quotient of a subdirect power of Xᵢ and a quotient of a subdirect power of Xⱼ for distinct i and j. All powers are finite. The pair may depend on the element.

The criterion applies to all ordinary formations of finite groups. Lean uses nonempty formations. The written argument covers the convention admitting the empty class.

## Statement review

Skiba asks about all subformations under intersection and generation. Lean defines generation by intersection of all formation upper bounds and proves both directions of the criterion. It tests H = G/T using normal subgroups of G above T. Every such H belongs to the formation, and taking T = 1 recovers the test on each member.

- [`K957.skiba`](K957/Theorem.lean#L125)

The [human statement decision](acceptance.json) of 13 December 2026 concerns the main theorem, `K957.skiba`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Shemetkov and Skiba reduced lattice laws to arbitrary tuples of singly generated formations. Skiba also characterized the Boolean case. Brandl studied normal subgroup lattices of individual groups. The search through 13 December 2026 found no earlier characterization testing just the three specified quotients and a cover of the same group.

See the [references](../../docs/walkthroughs/9.57.md#references) and the [scope of the search](../../docs/nilradical-v2/round-4.md#search-scope).

## Verification

Two recorded builds produced identical proof exports, and the statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem957
shasum -a 256 -c source.sha256
lake exe cache get
lake build K957
printf '%s\n' 'import K957' '#print axioms K957.skiba' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — three-quotient criterion, proof and formalization
- A. N. Skiba — problem proposer and earlier characterization of the Boolean case
- L. A. Shemetkov and A. N. Skiba — modularity and reduction to singly generated formations
- N. N. Vorob’ev, A. N. Skiba and A. A. Tsarev — later treatment of lattice laws and covers
- R. M. Bryant, R. A. Bryce and B. Hartley — generation by quotients of finite subdirect products
- R. Brandl — related criterion for distributive normal subgroup lattices
- A. Jayadevan — residuals and pullbacks in the solution of Kourovka 13.51
- Lean and mathlib contributors — formal foundations
