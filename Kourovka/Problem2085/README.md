# Tame almost primitive elements are surface words

[Kourovka Notebook · 20.85](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=170) · [Proof sketch](../../docs/walkthroughs/20.85.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Hypothesis.** Let w be nonprimitive in a free group F of finite rank r ≥ 2. Whenever a subgroup H contains a positive power of w, let n be the least positive exponent with wⁿ in H. Suppose wⁿ is primitive in H or [F : H] = n.

**Classification.** In some free basis, w is a product of r/2 commutators on disjoint basis pairs when r is even, or a product of squares c₁²⋯cᵣ². Both forms use the whole basis. Mixed products reduce to the second form.

Lean proves necessity up to a change of basis, with all subgroups allowed in the least-power test. The written proof also explains the known converse.

## Statement review

Lean uses the convention in the book cited by the Notebook. It tests the least positive power inside every subgroup, including subgroups of infinite index. One automorphism puts the word into blocks using each basis name exactly once as an argument. The final theorem makes all blocks of the same kind.

- [`K2085.classification`](K2085.lean#L61)
- [`K2085.no_other_tame`](K2085.lean#L47)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K2085.classification`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Konieczny, Rosenberger and Wolny classified products of separate generator powers. Brunner, Burns and Oates-Williams impose a simultaneous condition on several lifts. Wilton studies free splittings relative to a collection of lifts. The search through 12 December 2026 found no earlier classification for the individual-power test. Some older papers were available only through summaries.

See the [references](../../docs/walkthroughs/20.85.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds produced identical exports, and strict comparison of both statements, the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2085
shasum -a 256 -c source.sha256
lake exe cache get
lake build K2085
printf '%s\n' 'import K2085' '#print axioms K2085.classification' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — classification, proof and formalization
- G. Rosenberger and L. Wienke — problem proposers
- B. Fine, A. Moldenhauer, G. Rosenberger and L. Wienke — formulation and surface examples
- J. Konieczny, G. Rosenberger and J. Wolny — classification for products of separate basis powers
- C. C. Edmunds — quadratic normal forms
- H. Wilton — earlier use of Whitehead graphs after removing a lift
- Lean and mathlib contributors — formal foundations
