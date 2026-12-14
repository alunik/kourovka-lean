# A normal-valued ℓ-group with no abelian realization of its convex-subgroup lattice

[Kourovka Notebook · 12.54](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=64) · [Proof sketch](../../docs/walkthroughs/12.54.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**McCleary’s question.** There exists a normal-valued ℓ-group G such that C(G) is not isomorphic to C(A) for any abelian ℓ-group A. Here C(G) consists of all convex ℓ-subgroups of G ordered by inclusion.

**Conrad frames.** Consequently, a normal-valued Conrad frame need not be abelian. This answers Question 4.3.3 of Iberkleid, Martínez and McGovern negatively.

A value of an element is a convex ℓ-subgroup maximal among those omitting it. Normal-valued means that each value is normal in the intersection of the convex ℓ-subgroups strictly containing it. Both left and right translations preserve the lattice order.

## Statement review

Lean constructs one group of term functions, proves normality of every value in its cover and rules out an order isomorphism with the full convex ℓ-subgroup lattice of every abelian ℓ-group. The inclusion order determines all lattice operations. The Conrad frame statement follows by definition.

- [`K1254.kourovka_12_54`](K1254/Theorem.lean#L9)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K1254.kourovka_12_54`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

McCleary’s 1986 examples exclude even a normal-valued realization. Wehrung showed that countable ℓ-groups admit abelian realizations. The results of Iberkleid, Martínez and McGovern and of Ploščica and Wehrung extend this to normal-valued groups with at most ℵ₁ principal convex ℓ-subgroups. The sources checked through 14 December 2026 yielded no earlier normal-valued counterexample.

See the [references](../../docs/walkthroughs/12.54.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean builds produced identical proof exports, and the statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1254
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1254
printf '%s\n' 'import K1254' '#print axioms K1254.kourovka_12_54' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- S. H. McCleary — problem proposer and earlier examples without the normal-valued hypothesis
- W. Iberkleid, J. Martínez and W. Wm. McGovern — Conrad frames and countable families of splittings
- W. C. Holland and S. H. McCleary — ordered wreath products
- S. Wolfenstein and J. A. Read — normal-valued groups and the order inequality used here
- F. Wehrung — countable realization and earlier use of three comparisons
- M. Ploščica and F. Wehrung — abelian realization criterion in size at most ℵ₁
- Lean and mathlib contributors — formal foundations
