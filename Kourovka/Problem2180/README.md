# A finitely generated left-orderable group with two conjugacy classes

[Kourovka Notebook · 21.80](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=191) · [Proof sketch](../../docs/walkthroughs/21.80.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Existence.** There is a nontrivial finitely generated group G with a left-invariant total order such that for every x, y in G different from the identity, some t in G satisfies t x t⁻¹ = y.

**Consequence.** Every nonidentity element is conjugate to its square, so its powers have sublinear word length. This also gives the distortion property of 21.79.

Lean proves the full existence assertion in 21.80. The sketch deduces distortion for this group. The separate formalization of 21.79 proves existence by a different argument. The construction makes no claim about finite presentation.

## Statement review

Lean gives a nontrivial group with finite generation and a linear order preserved by left multiplication. For every pair of nonidentity elements the conjugator belongs to that very group. This gives exactly one nonidentity class alongside the identity class.

- [`K2180.answer`](K2180/Theorem.lean#L20)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K2180.answer`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Osin obtains two generators and two classes with torsion-freeness, leaving the order requirement open. Bludov and Glass obtain the order and conjugacy properties without guaranteeing finite generation. Uniform simplicity for the Hyde–Lodha groups permits products of conjugates and their inverses. The search through 12 December 2026 found no earlier complete answer in the sources checked.

See the [references](../../docs/walkthroughs/21.80.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

A clean build of the final theorem and its dependencies passed the statement comparison, axiom audit, ordinary and paranoid kernel checks, Nanoda and Comparator. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2180
shasum -a 256 -c source.sha256
lake exe cache get
lake build K2180
printf '%s\n' 'import K2180' '#print axioms K2180.answer' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

This project includes 45 modules from [21.79](../Problem2179/README.md). Build it in its own directory. The new proof constructs the conjugators inside the finitely generated group.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization, including the earlier work on 21.79
- Y. Lodha and A. Navas — problem proposers
- D. Osin — two-generated torsion-free groups with two conjugacy classes
- V. V. Bludov and A. M. W. Glass — embeddings into right-ordered groups with two conjugacy classes
- J. Hyde, Y. Lodha, A. Navas and C. Rivas — recurrent labellings and local actions on the line
- F. Le Roux and K. Mann — encoding homeomorphisms by shifts and commutators
- J. Belk, J. Hyde and F. Matucci — recursive copies in homeomorphisms of Cantor space
- Lean and mathlib contributors — formal foundations
