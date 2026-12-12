# A recurrence criterion for Liman’s intersection

[Kourovka Notebook · 8.33](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=29) · [Proof sketch](../../docs/walkthroughs/8.33.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Criterion.** For any a and b in a group G, the intersection of ⟨aⁿ, b⟩ over n ≥ 1 equals ⟨b⟩ if and only if there is a function f on G with values in {0, 1, 1/2, 1/3, …}, zero set ⟨b⟩, f(xb) = f(x) and a totally bounded family of translates x ↦ f(xaᵏ) for k ≥ 0 in the uniform norm.

**Uniform returns.** For the same scale of values, total boundedness is equivalent to requiring that for every ε > 0 some d ≥ 1 satisfies |f(xaᵈ) − f(x)| < ε for every x in G.

The criterion applies to arbitrary groups and includes all orders of a and b. The examples and the separate analysis of complexity in the space of marked groups are written arguments.

## Statement review

The exponent n + 1 in Lean ranges over every positive integer. The right side quantifies over a single function. At any tolerance each translate is approximated by one of finitely many initial translates, with the same choice at every point of G. The source also proves the equivalent uniform return condition.

- [`K833.kourovka_8_33`](K833/Endpoint.lean#L61)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K833.kourovka_8_33`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Carderi, Gaboriau, Le Maître and Stalder obtain related subgroup limits in Baumslag–Solitar groups. Bodart’s divisibility test anticipates part of the examples. The search through 12 December 2026 found no earlier general criterion in the sources checked.

See the [references](../../docs/walkthroughs/8.33.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

Two recorded builds gave matching exports, and the statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem833
shasum -a 256 -c source.sha256
lake exe cache get
lake build K833
printf '%s\n' 'import K833' '#print axioms K833.kourovka_8_33' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — criterion, proof and formalization
- F. N. Liman — problem proposer
- P. Hall, A. Erschler and C. Bodart — central extensions and earlier arguments for the examples
- E. Rauzy — earlier coding method for the separate complexity argument
- Lean and mathlib contributors — formal foundations
