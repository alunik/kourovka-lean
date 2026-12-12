# A compact open normal subgroup from local nilpotence

[Kourovka Notebook · 8.59](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=30) · [Proof sketch](../../docs/walkthroughs/8.59.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Theorem.** Let G be a Hausdorff locally compact group in which every finitely generated subgroup is nilpotent. If every proper closed normal subgroup of G is compact, then G contains a subgroup that is simultaneously compact, open and normal.

There is no assumption of compact generation, countability or a uniform bound on nilpotency class. The subgroup may be the whole group in the compact case.

## Statement review

Lean uses local nilpotence of the underlying abstract group, as in Protasov’s survey. Its compactness hypothesis applies to each proper closed normal subgroup. A single witness must satisfy all three properties in the conclusion. The proof derives the auxiliary density and covering statements internally.

- [`Protasov.kourovka_8_59`](Kourovka859/Theorem.lean#L20)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Protasov.kourovka_8_59`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Protasov rules out nonabelian topologically simple groups in the relevant setting. Cluckers and coauthors consider a related dense union of compact normal subgroups with an additional hypothesis. Willis proves a neighbourhood basis result for compactly generated nilpotent groups in the totally disconnected case. The search through 12 December 2026 found no earlier full answer in the sources checked.

See the [references](../../docs/walkthroughs/8.59.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds gave identical exports, and the axiom audit, both Lean kernel checks, Nanoda and the statement comparison passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem859
shasum -a 256 -c source.sha256
lake exe cache get
lake build Kourovka859
printf '%s\n' 'import Kourovka859' '#print axioms Protasov.kourovka_8_59' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and formalization, building on the argument for 8.86
- V. M. Poletskikh and I. V. Protasov — problem proposers
- I. V. Protasov — earlier work on topologically simple locally compact groups
- R. Cluckers, Y. Cornulier, N. Louvet, R. Tessera and A. Valette — related reduction using compact normal subgroups
- B. H. Neumann — earlier covering theorem for cosets
- Lean and mathlib contributors — formal foundations
