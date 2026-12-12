# Burnside dependency

The Lean port uses the [pinned upstream tree](https://github.com/ianklatzco/odd-order-lean/tree/2bf3398b48076d438a69c12948eed2121f50c8f0/OddOrder/Mathlib)
of `ianklatzco/odd-order-lean` at commit `2bf3398b48076d438a69c12948eed2121f50c8f0`.
The five Lean files in the original source archive are unmodified upstream sources. Copyright © 2026
Ian Klatzco and Rado Kirov, as marked in each file. The accompanying
[Apache License 2.0](LICENSE-Burnside) is the original license from that commit.

| Original path under `OddOrder/Mathlib/` | Author | Git blob |
| --- | --- | --- |
| `RepresentationTheory/ClassFunction.lean` | Ian Klatzco | `6a1112f7fe23ac8fd61db32a5c71d6fa661743cd` |
| `RepresentationTheory/ClassSum.lean` | Rado Kirov | `c1da8688be2f07eb5842558b1d559ecd186cc254` |
| `RepresentationTheory/CharacterArith.lean` | Rado Kirov | `39a67211d3623c07fd04553d3de2fe15ee4f32e7` |
| `RepresentationTheory/Burnside.lean` | Rado Kirov | `952bd14e76c48156eb4991055994d7361423c2dd` |
| `GroupTheory/SchurZassenhaus.lean` | Ian Klatzco | `be06f0ce8dd7d813d97628a8331df96a6995f850` |

The modified files under `K1939/` target Lean 4.36.0-rc1 with
Mathlib at `2cabef97b63d3275776b8b060d802de6a6fa1055`. Upstream targets Lean
4.32.0-rc1. The port changes imports, removes sections outside the proof,
updates conditional rewrite lemmas and local instances, and adapts the
group algebra proofs to the bundled `MonoidAlgebra` and its `coeff` map.

1. `BurnsideClassFunction.lean` contains the class function and character
   theory through second orthogonality, including the coefficient expansion
   `MonoidAlgebra.univ_sum_single` used by the port.
2. `BurnsideClassSum.lean` contains class sums and their multiplication rule.
3. `BurnsideCharacterArith.lean` contains degrees, integrality, the
   scalar-action lemma and character kernels.
4. `Burnside.lean` uses the two strict cardinality inequalities from
   `SchurZassenhaus.lean` and the proof of `burnside_solvable` from
   `Burnside.lean`. The added theorem `K1939.soluble_twoFive` expands
   `Nat.card G` over the set of possible prime factors `{2, 5}` and applies
   the general theorem.

When distributing the port, retain its copyright and modification notices
and include the attached license.
