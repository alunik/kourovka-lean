# When every proper closed subgroup is compact

[Kourovka Notebook · 8.86](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=32) · [Proof sketch](../../docs/walkthroughs/8.86.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Commutativity.** Let G be a noncompact Hausdorff locally compact group. Suppose that every finitely generated subgroup of G is nilpotent and every proper closed subgroup of G is compact. Then xy = yx for all x, y in G.

The result covers arbitrary cardinalities and allows the nilpotency class to depend on the finitely generated subgroup.

## Statement review

The theorem uses the usual Hausdorff convention for locally compact groups. It quantifies over every abstractly finitely generated subgroup and separately over every proper closed subgroup. The conclusion asserts commutativity of the given multiplication.

- [`Charin.kourovka_8_86`](Kourovka886/Theorem.lean#L22)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Charin.kourovka_8_86`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Poletskikh and Charin studied groups with compact inverse images of compact sets under power maps. Poletskikh and Shestakov obtained structure theorems with solubility assumptions, and Protasov studied compactness of the space of closed subgroups. The search through 12 December 2026 found no earlier solution under Charin’s hypotheses in the sources checked.

See the [references](../../docs/walkthroughs/8.86.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds produced matching theorem exports, and statement comparison, the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem886
shasum -a 256 -c source.sha256
lake exe cache get
lake build Kourovka886
printf '%s\n' 'import Kourovka886' '#print axioms Charin.kourovka_8_86' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and formalization
- V. S. Charin — problem proposer and earlier work on layerwise compact groups
- V. M. Poletskikh — earlier results with Charin and Shestakov
- S. S. Shestakov — structure results for groups with restrictions on their noncompact subgroups
- I. V. Protasov — related results on compact spaces of closed subgroups
- Lean and mathlib contributors — formal foundations
