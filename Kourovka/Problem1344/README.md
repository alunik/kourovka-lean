# Four colours need five translates

[Kourovka Notebook · 13.44](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=72) · [Proof sketch](../../docs/walkthroughs/13.44.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Counterexample.** The free group G on countably many generators has a partition into four nonempty cells such that A⁻¹AF ≠ G for every cell A and every subset F of at most four elements.

**Consequence.** Five is the least universal bound for four cells, by combining the counterexample with Slobodianiuk’s upper bound.

Lean proves the four-cell counterexample. The sharp bound of five uses an earlier theorem. The written argument also gives a lower bound of ⌊n²/4⌋ + 1 for n ≥ 4.

## Statement review

Protasov asks whether some cell of every n-cell partition admits a cover with at most n right multipliers. Lean gives one surjective colouring by four colours and excludes every choice of a colour and a set of at most four multipliers. The product A⁻¹AF has exactly the order used in the question.

- [`Protasov.kourovka_13_44`](Protasov/Notebook.lean#L63)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Protasov.kourovka_13_44`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Banakh, Ravsky and Slobodianiuk computed the value five for an invariant controlling the upper bound. Realising a lower bound requires an actual partition. Banakh and Frączyk give an alternative involving a triple product. The search through 12 December 2026 found no earlier four-cell counterexample in the sources checked.

See the [references](../../docs/walkthroughs/13.44.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

Three recorded builds gave matching theorem exports, and statement comparison, the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1344
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Protasov' '#print axioms Protasov.kourovka_13_44' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — free group counterexample, proof and formalization
- I. V. Protasov — problem proposer and earlier finite covering theorem
- S. Slobodianiuk — upper bound of five for four cells
- T. Banakh, O. Ravsky and S. Slobodianiuk — earlier combinatorial bounds for partitions
- Lean and mathlib contributors — formal foundations
