# Isomorphisms between Mader’s pullback groups

[Kourovka Notebook · 11.50](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=53) · [Proof sketch](../../docs/walkthroughs/11.50.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Classification.** Fix abelian groups A and C and a positive integer n with A[n] = 0. For a homomorphism f from C to A/nA, let X(f) consist of the pairs (a,c) with a + nA = f(c). The isomorphisms X(f) → X(g) correspond bijectively to triples (u,v,S) satisfying explicit projection and congruence conditions. Here u and v are endomorphisms of A ⊕ C with both composites equal to multiplication by n², and nS = 0.

**Coverage.** Each X(f) gives an exact sequence 0 → A → X(f) → C → 0. If nC = 0, every abelian extension with these ends is isomorphic to such a sequence by maps that fix both ends.

The classification concerns individual abstract isomorphisms throughout the displayed pullback family for fixed A, C and n. It allows arbitrary C. The written proof also explains how to impose prescribed automorphisms at the ends.

## Statement review

Mader asks for a classification using the displayed pullbacks and leaves the equivalence relation open. Lean takes arbitrary additive isomorphisms of the middle groups. Each triple recovers the graph of its map. The assertion that every extension arises this way uses nC = 0 and covers Mader’s highlighted case of torsion-free A.

- [`K1150.kourovka_11_50`](K1150/Endpoint.lean#L9)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K1150.kourovka_11_50`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Mader and Vinsonhaler already used these pullbacks for finite-rank completely decomposable A and finite C, including an isomorphism criterion when A is the regulator. Ensey’s proof supplies the endomorphism pair. The contribution here is to recover every individual isomorphism for arbitrary A with A[n] = 0 and arbitrary C by specifying the remaining subgroup and testing its two projections. The search through 12 December 2026 found no earlier statement of this full parametrization in the sources checked.

See the [references](../../docs/walkthroughs/11.50.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

Two recorded builds gave identical theorem exports, and the definition comparison, statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1150
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1150
printf '%s\n' 'import K1150' '#print axioms K1150.kourovka_11_50' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — parametrization by triples, proof and formalization
- A. Mader — problem proposer
- E. L. Lady and A. Mader — extensions of prime order
- A. Mader and C. Vinsonhaler — prior classification using pullbacks and regulators
- R. J. Ensey — construction of maps with scalar composites
- D. O. Cutler — comparison via multiples and bounded summands
- P. A. Bergh and D. A. Jorgensen — matrix factorization framework for the quotient
- Lean and mathlib contributors — formal foundations
