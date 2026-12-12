# Normal Engel sets without a common bound

[Kourovka Notebook · 15.37](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=90) · [Proof sketch](../../docs/walkthroughs/15.37.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Theorem.** Let G satisfy the minimum condition on centralizers of subsets and let X be invariant under conjugation. Suppose that for each ordered pair x, y in X, iteration of u ↦ u⁻¹y⁻¹uy starting at x eventually reaches 1. Then ⟨X⟩ is locally nilpotent and hypercentral.

**Consequence.** In such a group G the left Engel elements form the Hirsch–Plotkin radical.

Lean proves both conclusions about ⟨X⟩. The equality for left Engel elements is a written deduction answering A. Abdollahi’s Question 3.23.

## Statement review

Lean chooses the number of commutators after both elements of X. It tests local nilpotence on every finite subset of ⟨X⟩, including arbitrary words in the generators. Hypercentrality is expressed by finding, outside each proper subgroup, a normalizing element whose commutators with ⟨X⟩ lie in that subgroup.

- [`K1537.notebook_15_37`](K1537/Theorem.lean#L9)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1537.notebook_15_37`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Wagner’s earlier intersection theorem assumes that soluble subgroups generated from X are locally nilpotent and nilpotent-by-finite. For the left Engel consequence, Derakhshan and Wagner treated sub-icc groups and Baginski and Altınel announced the result for finite centralizer dimension. The search through 12 December 2026 found no earlier proof of the full ordered-pair statement.

See the [references](../../docs/walkthroughs/15.37.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded clean build, axiom audit, standard and paranoid kernel checks, Nanoda and comparison of the theorem and six definitions all passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1537
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1537
printf '%s\n' 'import K1537' '#print axioms K1537.notebook_15_37' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — unbounded ordered-pair theorem, proof and formalization
- F. O. Wagner — problem proposer, bounded case and method of intersections
- V. V. Bludov — hypercentrality of locally nilpotent groups with the minimum condition on centralizers
- A. Abdollahi — question on left Engel elements
- J. Derakhshan and F. O. Wagner — left Engel result for sub-icc groups
- P. Baginski and T. Altınel — announcement for finite centralizer dimension
- Lean and mathlib contributors — formal foundations
