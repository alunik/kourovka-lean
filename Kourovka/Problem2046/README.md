# Two faithful lattices on one Furstenberg boundary

[Kourovka Notebook · 20.46(a,b)](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=164) · [Proof sketch](../../docs/walkthroughs/20.46.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Theorem.** A second countable locally compact group G has two uniform lattices Γ₁ and Γ₂ acting faithfully on its Furstenberg boundary X. The Γ₁-action is topologically free and the Γ₂-action is not.

**Homogeneity.** The same X is equivariantly homeomorphic to G/H for a closed subgroup H of G.

A single example answers parts (a) and (b). Both actions are restrictions of the ambient group’s action on its universal minimal strongly proximal compact space.

## Statement review

Lean gives one continuous action and two discrete subgroups with compact quotients and invariant Borel probabilities. It proves both faithfulness assertions, the opposite density conclusions and a homogeneous space description. Universality uses positive unital functionals on continuous functions, the standard dual description of regular Borel probabilities.

- [`K2046.kourovka_20_46`](K2046/Result.lean#L12)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K2046.kourovka_20_46`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Le Boudec’s earlier comparison has a nontrivial kernel for the first lattice. Ursu’s coordinate argument explains how a permutation can prevent open fixed sets. The search through 12 December 2026 found no earlier example meeting both faithfulness requirements on a common homogeneous Furstenberg boundary.

See the [references](../../docs/walkthroughs/20.46.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded clean build, statement comparison, axiom audit and both Lean kernel replays passed, and Nanoda checked 34,807 declarations. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2046
shasum -a 256 -c source.sha256
lake exe cache get
lake build K2046
printf '%s\n' 'import K2046' '#print axioms K2046.kourovka_20_46' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — paired embeddings, verification of the common universal boundary and formalization
- A. Le Boudec — problem proposer and earlier tree and wreath-product lattices
- Y. Cornulier — restricted products and finite quotients of wreath products
- D. Ursu — fixed-point argument for permuted coordinates
- Lean and mathlib contributors — formal foundations
