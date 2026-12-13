# Compactness tested by normal closures

[Kourovka Notebook · 8.62](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=31) · [Proof sketch](../../docs/walkthroughs/8.62.md) · [December collection](../../docs/nilradical-v2/round-4.md)

## Result and scope

**Finite covers.** Write N(x) for the abstract normal closure of x in G. The space of closed normal subgroups is compact in the E-topology exactly when noncompact closed normal subgroups satisfy the descending chain condition and the following cover exists for every open U. Outside a compact set, all x with N(x) disjoint from U lie in a finite union of closed normal subgroups disjoint from U.

**Density.** Keeping the chain condition, one can replace the cover test by a density test. Let H be closed and normal in G. If S ⊆ H cannot be covered by a compact set together with finitely many proper closed subgroups of H normal in G, then the union of the individual N(x) for x ∈ S is dense in H.

Lean proves both characterizations for all locally compact Hausdorff groups, including the locally pronilpotent groups in the question.

## Statement review

Protasov asks for a description among locally compact locally pronilpotent groups. Lean gives necessary and sufficient conditions without using local pronilpotence. Its E-topology tests both intersection with and containment in arbitrary open sets. The compact set and the finite family may depend on the open set, and the same family must work for every qualifying element.

- [`K862.kourovka_8_62`](K862/Theorem.lean#L14)

The [human statement decision](acceptance.json) of 13 December 2026 concerns the main theorem, `K862.kourovka_8_62`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Komarov and Protasov treated nilpotent groups, and the Notebook records the discrete case as known. Protasov’s 1986 theorem tests closed subfamilies of the subgroup space. His lemmas also give the main ingredients for necessity here. The converse derives compactness from the behaviour of individual normal closures in G. The search through 13 December 2026 found no earlier statement of these intrinsic criteria in the sources checked.

See the [references](../../docs/walkthroughs/8.62.md#references) and the [scope of the search](../../docs/nilradical-v2/round-4.md#search-scope).

## Verification

Two recorded builds gave matching exports, and the theorem comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem862
shasum -a 256 -c source.sha256
lake exe cache get
lake build K862
printf '%s\n' 'import K862' '#print axioms K862.kourovka_8_62' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — finite cover and density criteria, proof and formalization
- I. V. Protasov — problem proposer and earlier compactness theorem for subspaces
- Yu. A. Komarov and I. V. Protasov — chain obstruction, compact containment and nilpotent case
- V. S. Muldagaliev and A. Zh. Askarova — account of the discrete locally nilpotent case
- Lean and mathlib contributors — formal foundations
