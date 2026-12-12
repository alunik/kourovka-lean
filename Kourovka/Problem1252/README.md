# Free lattice-ordered groups of finite rank are Hopfian

[Kourovka Notebook · 12.52](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=63) · [Proof sketch](../../docs/walkthroughs/12.52.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Hopficity.** Let F be free on a finite set in the variety of all lattice-ordered groups. Every surjective ℓ-homomorphism from F to itself is an automorphism.

**Substitution identity.** Let S and T each be a list of n lattice-group terms in n variables. If S(T(X)) = X in every lattice-ordered group, then T(S(X)) = X in every lattice-ordered group.

McCleary asks about finite ranks greater than one. The proof covers all finite ranks, including zero and one. The group may be noncommutative and its lattice order may be partial.

## Statement review

Lean expresses freeness by the unique extension of every assignment of the generators to any lattice-ordered group. Both left and right multiplication preserve the order. For every group endomorphism preserving joins and meets, Lean proves that surjectivity implies injectivity. This includes every rank in McCleary’s question.

- [`K1252.hopfian`](K1252.lean#L9)
- [`K1252.direct_finite`](K1252/Finish.lean#L23)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1252.hopfian`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Bludov, Glass, Kopytov and Medvedev give the equivalent question about an isomorphism to a proper quotient. Mundici’s Corollary 6.4(i) assumes commutativity at the start of §6. The search through 12 December 2026 found no earlier solution for the full variety in the sources checked.

See the [references](../../docs/walkthroughs/12.52.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

Two recorded clean builds gave identical theorem exports, and the statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1252
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1252
printf '%s\n' 'import K1252' '#print axioms K1252.hopfian' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and formalization
- S. H. McCleary — problem proposer
- D. Mundici — Hopficity of free abelian lattice-ordered groups of finite rank
- W. C. Holland — representation by increasing permutations of chains
- W. C. Holland and S. H. McCleary — finite diagrams for lattice-group terms
- A. Navas — approximation of orders on free groups
- J. C. Rebelo and H. Reis — related analytic perturbation methods for stabilizers
- Lean and mathlib contributors — formal foundations
