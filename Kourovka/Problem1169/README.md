# Reconstructing a permutation group from a pair stabilizer

[Kourovka Notebook · 11.69](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=54) · [Proof sketch](../../docs/walkthroughs/11.69.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Construction.** Mark distinct points a, b, c and put e = {a, b}. Let D be a permutation group preserving e setwise and acting transitively on its complement, with no element fixing c and exchanging a and b. Choose a permutation r with r(a) = b, r(b) = c and r(c) = a. Put L = D ∪ DrD ∪ Dr⁻¹D. Require uv ∈ L whenever u, v ∈ L and uv(e) meets e. Then G = LL is a group with the required transitivity properties and with pair stabilizer D.

**Exhaustion.** Every group in the question arises this way for each marked triple. A suitable r always exists in the group, and every such choice works. The recovered set L consists exactly of those g in G for which g(e) meets e.

**Equivalence.** Two resulting actions are permutation-isomorphic exactly when some bijection takes the marked pair and third point to their counterparts and conjugates L onto the corresponding set.

Lean proves construction, exhaustion and the equivalence criterion for arbitrary underlying sets. The abstract coset description and the reduction to four forms of products are written consequences.

## Statement review

Neumann’s flag consists of a point and an unordered pair of other points. Lean represents the pair by a two-element set and the distinguished point by a third entry. It requires transitivity on these flags and excludes transitivity on ordered triples of distinct points. The theorem applies to every infinite set, with no countability or closure hypothesis.

- [`K1169.classification`](K1169.lean#L7)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1169.classification`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

The classical extension criterion in Dixon and Mortimer starts with the entire point stabilizer. Li and Zhang treat finite graphs, and Ivanov gives presentations for groups already acting on complexes. Sullivan’s homogeneous hypertournaments supply many countable examples. The search through 12 December 2026 found no earlier parametrization by this pair stabilizer test in the sources checked.

See the [references](../../docs/walkthroughs/11.69.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

Two recorded builds gave identical theorem exports, all 18 definitions matched the reference, and the axiom audit, both Lean kernel checks, Nanoda and Comparator passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1169
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1169
printf '%s\n' 'import K1169' '#print axioms K1169.classification' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — pair stabilizer construction, equivalence criterion, proof and formalization
- P. M. Neumann — problem proposer
- W. A. Manning and E. Witt — classical methods for transitive extensions
- J. D. Dixon and B. Mortimer — double coset criterion for extending a point stabilizer
- C. H. Li and H. Zhang — finite graph formulation using paths of length two
- N. V. Ivanov — related presentation methods for actions on complexes
- Lean and mathlib contributors — formal foundations
