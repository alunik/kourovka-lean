# An equal-order subgroup partition with nonabelian members

[Kourovka Notebook · 17.1](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=112) · [Proof sketch](../../docs/walkthroughs/17.1.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Partition theorem.** There is a finite group G and a family of proper nontrivial subgroups of G of equal order such that each nonidentity element lies in exactly one member and at least one member is nonabelian.

**Construction.** For every odd prime p, the construction gives a group of order p¹⁸ with parts of order p³. Exactly p² parts are nonabelian.

The Lean proof establishes existence using p = 3. A general lemma gives the order and partition properties for suitable cubic field extensions. The count of nonabelian members is a written consequence.

## Statement review

Lean requires a finite group and a family of proper nontrivial subgroups. Unique membership off the identity gives full coverage and pairwise trivial intersections. Two noncommuting elements must lie in the same member. The proof uses the field of 27 elements to exhibit such a family.

- [`Isaacs.notebook_17_1`](Isaacs/Notebook.lean#L66)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Isaacs.notebook_17_1`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Isaacs gave nonabelian ambient groups partitioned into abelian members and asked whether a member could be nonabelian. Pannone studied restrictions on equal-order partitions. Cat’s answer to 15.26 guarantees an abelian member, which is compatible with this example. The search through 12 December 2026 found no earlier example answering 17.1.

See the [references](../../docs/walkthroughs/17.1.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

Three builds gave the same theorem export, which passed both Lean kernel checks, Nanoda and comparison with an independently stated reference. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem171
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Isaacs' '#print axioms Isaacs.notebook_17_1' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- I. M. Isaacs — original question and prime exponent restriction
- A. Abdollahi — Notebook proposer
- V. Pannone — partitions containing a prescribed subspace
- M. Lavrauw and G. Van de Voorde — exposition of the geometry of Segre varieties
- G. Cat — related result on abelian members in Problem 15.26
- Lean and mathlib contributors — formal foundations
