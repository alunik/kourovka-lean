# Two commensurated subgroups with trivial intersection

[Kourovka Notebook · 20.19](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=160) · [Proof sketch](../../docs/walkthroughs/20.19.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**A strict inequality.** In F(a, b) there is a commensurated subgroup K containing b such that every nonidentity element of K has more occurrences of b than of a in its reduced word, counting both signs.

**The two subgroups.** Let A = K and let B be its image under interchange of a and b. Both are infinite, A ∩ B = {1}, and for H equal to A or B the index [H : H ∩ gHg⁻¹] is finite for every g in F(a, b).

Lean proves the existence of the two subgroups in the free group of rank two. Its Cayley graph is a tree and its abelianization is ℤ², so the same example answers the non-elementary hyperbolic alternative as a written consequence.

## Statement review

The formal group is the free group on two letters. The finite relative index is taken inside H for every ambient conjugator, exactly as in the question. Infinitude is asserted for both subgroup carriers and their meet is the identity subgroup. A separate theorem supplies the strict inequality on reduced words.

- [`Caprace.kourovka_20_19`](Caprace.lean#L28)
- [`Caprace.exists_letter_bias`](Caprace.lean#L23)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Caprace.kourovka_20_19`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Caprace, Kropholler, Reid and Wesolek give infinite commensurated subgroups with trivial intersection in an irreducible lattice. Results on anti-tori concern pairs of periodic directions and need not yield a free group on those directions. The sources checked yielded no earlier example with the required free or non-elementary hyperbolic ambient group.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/20.19.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded clean build compiled all 63 Lean modules with only the three standard axioms at both endpoints, and a fresh Lean kernel replay passed. This project has no recorded Comparator or Nanoda check. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2019
shasum -a 256 -c source.sha256
lake update
lake exe cache get
lake build
printf '%s\n' 'import Caprace' '#print axioms Caprace.kourovka_20_19' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- P.-E. Caprace — problem proposer
- P.-E. Caprace, P. H. Kropholler, C. D. Reid and P. Wesolek — related example in a product lattice
- Lean and mathlib contributors — formal foundations
