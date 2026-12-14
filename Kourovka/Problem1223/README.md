# A recurrence and a lower bound for the permutability index of Sₙ

[Kourovka Notebook · 12.23](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=61) · [Proof sketch](../../docs/walkthroughs/12.23.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**Exact recurrence.** For S ⊆ Sₙ and g ∈ Sₙ put b(∅,g) = 1 if g is the identity and 0 otherwise. For nonempty S, sum b(S ∖ {a},a⁻¹g) over a ∈ S and cap the sum at 2 to obtain b(S,g). The index p(Sₙ) is 1 + max{|S| ∣ b(S,g) = 1 for some g}.

**Lower bound.** Let M be a finite set of positive integers and k a positive integer. If the sum of m² over m ∈ M is at most n and the least common multiple of M is at least k³, then p(Sₙ) > k.

**Growth.** In particular p(Sₙ) > k whenever r is a nonnegative integer, k is a positive integer, r³ ≤ n and (r + 1)k³ ≤ 2ʳ.

The recurrence determines the least k ≥ 2 for all n, including the trivial groups at n = 0 and 1. It compares each reordered product with the original product. For N = n!, the full table has N·2ᴺ entries.

## Statement review

Gutsan asks for the least length at which every tuple admits a nonidentity permutation preserving its given product. Lean quantifies over all tuples, including those with repetitions, and proves that the recurrence gives this minimum. It also proves both finite lower bounds.

- [`K1223.kourovka_12_23`](K1223/Theorem.lean#L83)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K1223.kourovka_12_23`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Passman proved n + 1 ≤ p(Sₙ) < 2√(n!) for n ≥ 3. His value n for the rewritable degree allows two arbitrary orders to agree. Robison reported p(S₅) = 8 in 1990. His full algorithm was unavailable for comparison. The search through 14 December 2026 found no earlier instance of the stated growth bound. The general subset method and the small values have prior work.

See the [references](../../docs/walkthroughs/12.23.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean build, frozen statement comparison, axiom audit, Lean kernel replays and Nanoda check passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1223
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1223
printf '%s\n' 'import K1223' '#print axioms K1223.kourovka_12_23' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — recurrence for this index, modular construction, proof and formalization
- M. Gutsan — problem proposer
- D. S. Passman — bounds for symmetric groups and positional encodings
- R. D. Blyth, D. J. S. Robinson and A. D. Robison — earlier rewriting results and computations
- A. Björklund, T. Husfeldt, P. Kaski and M. Koivisto — subset recurrence for permanents over semirings
- Lean and mathlib contributors — formal foundations
