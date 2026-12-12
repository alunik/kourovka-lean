# A torsion-free abelian group with no Archimedean lattice order

[Kourovka Notebook · 16.47](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=106) · [Proof sketch](../../docs/walkthroughs/16.47.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Counterexample.** There exists a torsion-free abelian group G with no translation-invariant lattice order in which nx ≤ y for all positive integers n implies x ≤ 0.

**Written cardinality argument.** With 𝔠 the cardinality of the reals, the example has cardinality 𝔠⁺. Every torsion-free abelian group of cardinality at most 𝔠 embeds in the additive reals and hence admits such an order.

The obstruction concerns a lattice order on the original group. The order is allowed to be partial, and no order unit is assumed. Lean proves the counterexample. The sharp size is established in the written argument.

## Statement review

Lean constructs a torsion-free additive commutative group and rules out every lattice on it compatible with addition and the bounded-multiples condition. Its natural-number quantifier includes zero, which gives the same condition since a proposed upper bound y may be replaced by its join with zero.

- [`Conrad.kourovka_16_47`](Conrad.lean#L75)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Conrad.kourovka_16_47`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

The Notebook credits Conrad. The ordered-groups problem list attributes the same question to Weinberg and records the positive answer up to the continuum. Martinez asked which groups admit such orders. The sources checked yielded no earlier counterexample. The general classification remains a separate question.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/16.47.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded builds, statement comparison, axiom audit and Lean and Nanoda proof replays passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1647
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Conrad' '#print axioms Conrad.kourovka_16_47' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — counterexample and Lean formalization
- P. Conrad — problem attribution in the Notebook
- V. M. Kopytov and N. Ya. Medvedev — communicators
- E. C. Weinberg — attribution in the ordered-groups problem list
- J. Martinez — earlier classification question
- V. V. Bludov, A. M. W. Glass, V. M. Kopytov and N. Ya. Medvedev — positive range up to the continuum
- Lean and mathlib contributors — formal foundations
