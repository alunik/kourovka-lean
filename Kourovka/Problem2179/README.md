# A finitely generated left-orderable group with every element distorted

[Kourovka Notebook · 21.79](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=191) · [Proof sketch](../../docs/walkthroughs/21.79.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Existence.** There is a nontrivial group G with a left-invariant total order and a finite symmetric generating set S such that |gⁿ|ₛ / n tends to zero for every g in G.

The same generating set works for every element of the group. The proof gives neither finite presentability nor a conclusion about the number of conjugacy classes.

## Statement review

Lean requires a nontrivial group with a left-invariant linear order. It chooses a single finite generating family before quantifying over the group elements. The limit uses shortest signed words in the generated subgroup itself and runs over all natural exponents.

- [`K2179.answer`](K2179/Theorem.lean#L16)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K2179.answer`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

The GAGTA 2023 report records the question under Navas’s name. Bludov and Glass give an embedding without a finite-generation guarantee. Le Roux and Mann encode a prescribed sequence of maps. Here the words to shorten include those using the encoding maps themselves. The search through 12 December 2026 found no earlier full answer in the sources checked.

See the [references](../../docs/walkthroughs/21.79.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded clean and protected builds, statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2179
shasum -a 256 -c source.sha256
lake exe cache get
lake build K2179
printf '%s\n' 'import K2179' '#print axioms K2179.answer' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- Y. Lodha and A. Navas — problem proposers
- J. Hyde, Y. Lodha, A. Navas and C. Rivas — recurrent labellings and local actions on the line
- J. Belk, J. Hyde and F. Matucci — recursive binary maps and commutator extraction
- F. Le Roux and K. Mann — encoding sequences by shifts
- Lean and mathlib contributors — formal foundations
