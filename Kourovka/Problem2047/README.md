# A faithful free group action with an open fixed set

[Kourovka Notebook · 20.47](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=164) · [Proof sketch](../../docs/walkthroughs/20.47.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Counterexample.** There is a faithful minimal action of F₇ on a Cantor space X for which the weak orbit closure of every Borel probability measure contains every point mass, yet the points with trivial stabilizer are not dense.

One example in rank seven disproves the implication. The construction makes no claim about the smallest possible rank.

## Statement review

The Notebook defines topological freeness by density of points with trivial stabilizer. Lean proves failure of precisely this density for an injective action by homeomorphisms, proves every point orbit dense and puts every Dirac mass in the weak closure of every probability orbit.

- [`K2047.kourovka_20_47`](K2047/Theorem.lean#L15)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K2047.kourovka_20_47`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Le Boudec’s argument for extreme proximality, also noted by SauersML, moves an entire closed set. Strong proximality only requires concentration of measures. The rank-two actions of Flores and coauthors factor through proper quotients. The search through 12 December 2026 found no earlier full answer in the sources checked.

See the [references](../../docs/walkthroughs/20.47.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds produced identical theorem exports, and statement comparison, the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2047
shasum -a 256 -c source.sha256
lake exe cache get
lake build K2047
printf '%s\n' 'import K2047' '#print axioms K2047.kourovka_20_47' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- A. Le Boudec and N. Matte Bon — problem proposers
- A. Le Boudec — obstruction under extreme proximality
- G. Elek and N. Monod, D. Kerr and R. Tucker-Drob, M. G. Benli and A. Özdemir — earlier constructions using labelled shifts
- Lean and mathlib contributors — formal foundations
