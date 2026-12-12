# When the two central series agree

[Kourovka Notebook · 14.90](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=84) · [Proof sketch](../../docs/walkthroughs/14.90.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Theorem.** Let P be a group of order pᵐ with p prime, m = 2n + e and e equal to 0 or 1. Write its number of conjugacy classes as pᵉ + (p² − 1)(n + (p − 1)a). There is a positive integer t depending only on a such that, for every such P of class c, γᵢ(P) = Zⱼ(P) whenever i + j = c + 1 and t ≤ i ≤ c + 1.

The same threshold works for every prime and every group of the given abundance. The proof gives existence without an explicit formula for t.

## Statement review

Lean chooses t after the abundance and before the prime, order and group. The order and conjugacy class equations concern the same group. The lower series starts at the whole group at index zero in Lean, so index i − 1 represents γᵢ. The range includes the automatic equality of the trivial subgroups at i = c + 1.

- [`Kourovka1490.kourovka_14_90`](Kourovka1490.lean#L12)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Kourovka1490.kourovka_14_90`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Jaikin-Zapirain bounds the order exponent in terms of the abundance and the prime. Bonmassar and Scoppola obtain coincidence under a normal subgroup condition. The search through 12 December 2026 found no earlier uniform threshold in the sources checked. The paper of Vera-López and Larrea on class counts and normal sections was available through its author’s review only.

See the [references](../../docs/walkthroughs/14.90.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded clean build, axiom audit, Lean kernel replay, Nanoda check and statement comparison passed, with both negative controls rejected. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1490
shasum -a 256 -c source.sha256
lake exe cache get
lake build Kourovka1490
printf '%s\n' 'import Kourovka1490' '#print axioms Kourovka1490.kourovka_14_90' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

The proof uses the [uniform coclass bound for 14.89(a)](../Problem1489a/README.md). The requisite modules are included in this project.

## Credits

- Nilradical v2.0.0 — central series theorem, companion coclass bound and formalization
- G. Fernández-Alcober — problem proposer
- P. Hall — conjugacy class formula defining abundance
- A. Jaikin-Zapirain — bounds for finite p-groups of fixed abundance
- M. Avitabile and G. Jurman — restrictions on the second diamond in thin Lie algebras
- Lean and mathlib contributors — formal foundations
