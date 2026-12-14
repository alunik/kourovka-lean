# A countable locally linear group outside all finitely presented groups

[Kourovka Notebook · 5.16](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=16) · [Proof sketch](../../docs/walkthroughs/5.16.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**Local linearity.** There is a countable group G such that for each finitely generated subgroup U of G there are a natural number n and an injective homomorphism U → GLₙ(ℂ).

**Failure of embedding.** For this same G, every homomorphism from G to any finitely presented group has a nontrivial kernel.

The field is always ℂ. The dimension may depend on the subgroup. The target can have an unsolvable word problem.

## Statement review

The Notebook allows the field and dimension to vary with the finitely generated subgroup. Lean supplies the same field ℂ throughout and rules out an injective homomorphism to any finitely presented group. It proves the required fact about free generation in a finitely presented complex linear group within the formalization.

- [`K516.kourovka_5_16`](K516/Theorem.lean#L16)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K516.kourovka_5_16`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Baumslag, Cannonito and Miller proved the bounded-degree case in 1977. Their separate example with a locally solvable word problem contains finitely generated groups that are not linear. Yang and Zhang used Kazachkov’s work to encode nonhalting in free generation. Here the key step preserves the test after arbitrary homomorphisms, so an embedding of the entire union would enumerate a set that is not computably enumerable. The sources checked through 14 December 2026 yielded no earlier resolution of the unrestricted question.

See the [references](../../docs/walkthroughs/5.16.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean build, frozen statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem516
shasum -a 256 -c source.sha256
lake exe cache get
lake build K516
printf '%s\n' 'import K516' '#print axioms K516.kourovka_5_16' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, non-embedding argument and formalization
- F. B. Cannonito and C. F. Miller III — problem proposers
- G. Baumslag, F. B. Cannonito and C. F. Miller III — bounded-degree theorem and an earlier obstruction for a different union of groups
- I. Kazachkov — free subgroups with undecidable membership
- J. Yang and X. Zhang — undecidability of free generation by two integral matrices and the cyclic shift construction
- Dugongue — related cyclic shift argument for braids
- F. Berlai and J. de la Nuez González — linearity of graph products
- Lean and mathlib contributors — formal foundations
