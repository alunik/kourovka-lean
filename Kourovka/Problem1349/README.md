# Infinitely many ultrafilters force two dense sets

[Kourovka Notebook · 13.49](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=72) · [Proof sketch](../../docs/walkthroughs/13.49.md) · [December collection](../../docs/nilradical-v2/round-2.md)

## Result and scope

**Theorem.** Let G be a Hausdorff topological group. If infinitely many free ultrafilters on G converge to 1, there is a subset S of G such that S and its complement are both dense.

**Consequence.** In an irresolvable Hausdorff topological group, only finitely many ultrafilters can converge to the identity.

Lean proves the Hausdorff statement in every cardinality, including the reduction using the theorem for 17.51. A short separate argument covers the convention allowing non-Hausdorff groups.

## Statement review

Protasov uses the Hausdorff convention for this question. Lean assumes a Hausdorff topological group of arbitrary cardinality and an infinite set of ultrafilters containing every cofinite set and every neighbourhood of the identity. These conditions express freeness and convergence. The conclusion gives a dense set with dense complement, so the two pieces are disjoint and cover the group.

- [`Kourovka1349.kourovka_13_49`](Kourovka1349/Theorem.lean#L11)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Kourovka1349.kourovka_13_49`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Protasov asked the equivalent finiteness question for irresolvable groups. Under the continuum hypothesis, Zelenyuk constructed irresolvable examples with prescribed finite numbers of converging free ultrafilters. His later work controls images under a support projection. Here the colouring uses the full family of ultrafilters. The search through 12 December 2026 found no earlier general answer in the sources checked.

See the [references](../../docs/walkthroughs/13.49.md#references) and the [scope of the search](../../docs/nilradical-v2/round-2.md#search-scope).

## Verification

The recorded builds included the proof of 17.51, and the frozen statement comparison, axiom audit, both Lean kernel checks and Nanoda check passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1349
shasum -a 256 -c source.sha256
lake exe cache get
lake build Kourovka1349
printf '%s\n' 'import Kourovka1349' '#print axioms Kourovka1349.kourovka_13_49' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

This project includes the modules for the [dense partition theorem in 17.51](../Problem1751/README.md).

## Credits

- Nilradical v2.0.0 — colouring, reduction and formalization, including the proof of 17.51
- V. I. Malykhin — problem proposer
- I. V. Protasov — communication of the problem and equivalent questions on ultrafilters
- Y. Zelenyuk — earlier finite examples, support projections and the countable case of the reduction
- Lean and mathlib contributors — formal foundations
