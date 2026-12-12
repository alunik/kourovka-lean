# Abundance bounds coclass across all primes

[Kourovka Notebook · 14.89(a)](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=84) · [Proof sketch](../../docs/walkthroughs/14.89a.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Abundance.** Write |P| = pᵐ with m = 2n + e and e ∈ {0, 1}. The abundance a is determined by k(P) = n(p² − 1) + pᵉ + a(p² − 1)(p − 1), where k(P) counts conjugacy classes.

**Uniform bound.** For every a ≥ 0 there is an integer r such that m ≤ cl(P) + r for every finite p-group P of abundance a and every prime p.

Part (a) for all finite p-groups. Part (b), on the size of a centralizer, was settled by Jaikin-Zapirain.

## Statement review

Lean chooses r after the abundance a and before the prime, the order and the group. The hypotheses give the exact order and Hall’s class count. The conclusion bounds the difference between the order exponent and the nilpotency class, precisely the coclass in part (a).

- [`Kourovka1489.kourovka_14_89a`](Kourovka1489/Solution.lean#L99)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Kourovka1489.kourovka_14_89a`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Poland treated abundance zero. Jaikin-Zapirain bounded the order exponent by h(a)p⁶ and obtained the uniform centralizer bound in part (b). His later finiteness theorem assumes a fixed bound on the ratio of the class count to the order exponent. That ratio can grow with p in Hall’s formula. The sources checked through 12 December 2026 yielded no earlier uniform coclass bound for part (a).

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/14.89a.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded build, statement comparison, axiom audit, Lean kernel replay and independent Nanoda check passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1489a
shasum -a 256 -c source.sha256
lake exe cache get
lake build Kourovka1489
printf '%s\n' 'import Kourovka1489' '#print axioms Kourovka1489.kourovka_14_89a' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — uniform bound, proof and formalization
- E. A. O’Brien and A. Shalev — problem proposers
- G. Fernández-Alcober — Notebook contributor
- P. Hall — conjugacy class formula
- J. Poland — the case of zero abundance
- A. Jaikin-Zapirain — prime-dependent order bound and the answer to part (b)
- Lean and mathlib contributors — formal foundations
