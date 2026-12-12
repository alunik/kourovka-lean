# Which groups are quotients of a power of the integers?

[Kourovka Notebook · 11.89](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=56) · [Proof sketch](../../docs/walkthroughs/11.89.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Input.** Let I be an infinite set of size κ and B the group of integer functions on I with finite range. Call a sequence uₙ in B admissible if, for each i in I, uₙ(i) is eventually zero.

**Criterion.** An abelian group A is an image of the full product ℤᴵ exactly when |A| ≤ 2^κ and there is an additive map m from B to A satisfying two conditions. For every admissible sequence the equations yₙ = m(uₙ) + (n + 2)yₙ₊₁ have a solution in A. Every element of A occurs as y₀ for some admissible sequence and some solution.

**Construction.** Choose an abelian group L and a finitely additive L-valued function on all subsets of I. It determines an additive map m from B to L. In the group of L-valued sequences modulo differences (bₙ − (n + 2)bₙ₊₁) with b₀ = 0, take the subgroup of classes of (m(uₙ)) for admissible sequences. Add any divisible abelian summand of size at most 2^κ. These outputs give exactly the images up to isomorphism.

The source is the unrestricted Cartesian product for any infinite I. The equations may be solved separately. The construction allows repeated isomorphism types and places no restriction on the kernel of the surjection.

## Statement review

Lean uses all functions from I to ℤ and a surjective additive homomorphism. It expresses the size bound by an injection into the power set of I. One map m serves all inputs, while the solutions may vary with each sequence. Separate declarations construct every output, recover a given image and identify maps on B with finitely additive data.

- [`Rychkov.kourovka_11_89`](Rychkov/Notebook.lean#L90)
- [`Rychkov.constructed_image`](Rychkov/Notebook.lean#L58)
- [`Rychkov.recover`](Rychkov/Notebook.lean#L83)
- [`Rychkov.finitelyAdditive_iff`](Rychkov/Measures.lean#L170)
- [`Rychkov.measureEquiv`](Rychkov/Measures.lean#L180)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Rychkov.kourovka_11_89`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Nunke’s splitting theorem concerns countable products. Dugas and Göbel and Huber impose conditions on the kernel or on the map between products. Wald treats countably supported inputs and explains why the same splitting fails for full uncountable products. The sources checked yielded no earlier description by these tests for all infinite cardinalities.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/11.89.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded checks include comparison of the criterion with a separate statement, plus Lean replay, Nanoda replay and an axiom audit covering the criterion and the construction. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1189
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Rychkov' '#print axioms Rychkov.kourovka_11_89' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and Lean formalization
- S. V. Rychkov — problem proposer
- R. J. Nunke — countable product theorem and factorial recurrences
- B. Goldsmith, T. Kelly and S. L. Wallutis — cotorsion images in the countable case
- M. Dugas, R. Göbel, M. Huber and B. Wald — earlier results for restricted kernels or supports
- R. Göbel and S. Shelah — use of bounded functions to detect homomorphisms
- Lean and mathlib contributors — formal foundations
