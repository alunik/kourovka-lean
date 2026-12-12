# Bounded group words and unbounded positive words

[Kourovka Notebook · 21.16](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=181) · [Proof sketch](../../docs/walkthroughs/21.16.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Group words.** There is a group G such that for each group generating set S there is an integer N for which every element is a product of at most N letters from S ∪ S⁻¹.

**Positive words.** The same G has a subset U generating it as a monoid for which no finite bound on the lengths of shortest words in U exists.

The bound for group words may depend on the generating set. Positive words may be empty and may use only the specified letters. This answers the separation part of Bergman’s Question 9.

## Statement review

The two clauses use one group. Lean quantifies over every generating set of signed words and then asks for a bound uniform in the element. It exhibits a single positive generating set and proves that every radius misses some element.

- [`Width.kourovka_21_16`](Width.lean#L14)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Width.kourovka_21_16`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Bergman settled the implication in the presence of uncountable cofinality. Khelif’s example separates group width from strong boundedness. Maltcev, Mitchell and Ruškuc discuss its semigroup width. A public investigation by Alec Kriebel left the separation open. The search through 12 December 2026 located no earlier separating example, though Khelif’s longer preprint was unavailable.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/21.16.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded builds produced identical theorem exports, with both Lean kernel checks, Nanoda, statement comparison and the three-axiom audit passing. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2116
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Width' '#print axioms Width.kourovka_21_16' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction of the generating set, proof and formalization
- G. M. Bergman — problem proposer and earlier results on symmetric groups
- M. Droste and R. Göbel — boundedness of direct powers of the countable symmetric group
- G. Behrendt — generalized wreath product framework
- A. Khelif and V. Maltcev, J. D. Mitchell and N. Ruškuc — related results on cofinality and semigroup width
- A. Kriebel — earlier partial investigation of the separation question
- Lean and mathlib contributors — formal foundations
