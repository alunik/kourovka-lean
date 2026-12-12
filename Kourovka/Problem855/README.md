# Unique factorization of quasivarieties of groups

[Kourovka Notebook · 8.55](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=30) · [Proof sketch](../../docs/walkthroughs/8.55.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Product.** The product AB consists of groups with a normal subgroup in A and corresponding quotient in B. Quasivarieties satisfying some nontrivial group identity form a free monoid under this product.

**Free semigroup.** Removing the class consisting of the trivial groups gives a free semigroup on the indecomposable nonunit classes. In the monoid the empty word represents the trivial class.

Each quasivariety may satisfy its own identity. The proof allows groups of arbitrary cardinality and imposes no restriction on torsion or solubility.

## Statement review

Lean expresses a quasivariety through finite multiplication tables and direct products. It proves closure under extension products and a unique ordered list of indecomposable factors for each class satisfying a nontrivial law. Separately checked Lean results relate the table definition to finite implication rules and construct the free monoid and free semigroup equivalences.

- [`K855.kourovka_8_55`](K855/Theorem.lean#L63)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K855.kourovka_8_55`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

The Neumanns treated varieties, where homomorphic images stay in the class. Fëdorov proved left cancellation and several cases of right cancellation and freeness for quasivarieties. Budkin studied restricted wreath products and Matveev treated representations. The search through 12 December 2026 found no previous general factorization theorem in the sources checked.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/8.55.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds produced matching exports, and the axiom audit, both Lean kernel checks, Nanoda and the completed statement comparison and controls passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem855
shasum -a 256 -c source.sha256
lake exe cache get
lake build K855
printf '%s\n' 'import K855' '#print axioms K855.kourovka_8_55' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — general proof and formalization
- A. Yu. Olshanskii — problem proposer
- B. H. Neumann, H. Neumann and P. M. Neumann — wreath products and factorization of varieties
- A. N. Fëdorov — shortest laws, residual embeddings and partial freeness for quasivarieties
- A. I. Budkin — passage to restricted wreath products
- A. A. Matveev — related factorization for representations of groups
- Lean and mathlib contributors — formal foundations
