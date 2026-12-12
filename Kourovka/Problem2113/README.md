# A free dual of the largest possible rank

[Kourovka Notebook · 21.13](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=180) · [Proof sketch](../../docs/walkthroughs/21.13.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Maximal rank.** There exists a subgroup H ≤ ℤ^ℕ for which Hom(H, ℤ) is free abelian of rank 2^𝔠, with 𝔠 = 2^ℵ₀.

**Basis.** For Bergman’s subgroup of sequences with 2-adically compact range closure in ℤ, the limits along all ultrafilters on ℕ form a basis of the full integer dual.

The dual consists of all additive homomorphisms to the ordinary integers. Lean proves freeness and the exact rank. Maximality follows by counting all integer-valued functions on a group of cardinality at most 𝔠.

## Statement review

Lean gives one subgroup of all integer sequences whose entire additive dual is free over ℤ and has rank 2^(2^ℵ₀). Cantor’s theorem makes this strictly larger than the continuum, as Bergman asks.

- [`MaxDual.kourovka_21_13`](Dual.lean#L72)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `MaxDual.kourovka_21_13`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Bergman obtained rank 𝔠 for Problem 17.24 and suggested using ultrafilter limits to go further. Blass, Irwin and Schlitt used a related divisibility argument, and ATLAS gave a 2-adic proof of the earlier case on Cantor space. The sources checked through 12 December 2026 yielded no earlier proof of the larger rank.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/21.13.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded builds gave matching theorem exports, accepted by both Lean kernel modes and Nanoda, with a successful statement comparison and only the three standard axioms. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2113
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Dual' '#print axioms MaxDual.kourovka_21_13' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — spanning argument, maximal rank and formalization
- G. M. Bergman — problem proposer, earlier continuum rank, candidate subgroup, evaluation maps and filter criterion
- A. Blass, J. Irwin and G. Schlitt — earlier question and divisibility argument
- ATLAS contributors — related 2-adic proof for the earlier continuum case
- Lean and mathlib contributors — formal foundations
