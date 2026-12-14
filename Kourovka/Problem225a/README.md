# Groups with finitely many bi-orders

[Kourovka Notebook · 2.25(a)](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=7) · [Proof sketch](../../docs/walkthroughs/2.25a.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**Sign test.** A subgroup H of G passes if, for every finite set of nonidentity elements, one can choose each element or its inverse so that closing the choices under multiplication and conjugation in G never produces 1. The closure also includes xh whenever it contains x outside H and h belongs to H.

**Subsets to count.** For each H that passes, take every nonzero homomorphism χ from H to the additive real numbers that vanishes on each conjugate of H strictly contained in H. Require the normalizer of H to preserve the set of h with χ(h) > 0. Form the union of all G-conjugates of this set, counting equal unions once.

**Criterion.** The number of bi-orders on G is finite, allowing zero, exactly when there are finitely many distinct unions. It is positive and finite exactly when there are finitely many such unions and G itself passes the sign test.

The criterion applies to every group, with no restriction on cardinality, finite generation or solubility. A bi-order is a total order preserved by left and right multiplication. Distinct relations count separately, including an order and its reverse when they differ.

## Statement review

The Notebook asks which groups are linearly orderable in finitely many ways. Lean counts strict total orders on the given group with both translation laws. It proves the criterion both with and without a requirement that an order exist. The numerical bounds and equivalent formulation using eigenlines are written consequences.

- [`K225.kourovka_2_25a`](K225/Theorem.lean#L59)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K225.kourovka_2_25a`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Iwasawa described orders using a whole chain of convex subgroups. Kokorin and Kopytov gave a test for relative convexity and already combined conjugates of a positive set over each orbit of jumps. The step here is to count the distinct unions obtained across all eligible individual subgroups. Medvedev and Lupini construct groups with prescribed numbers of orders. The sources checked through 14 December 2026 yielded no earlier unrestricted finiteness criterion of this form.

See the [references](../../docs/walkthroughs/2.25a.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean build, frozen statement comparison, axiom audit, default and paranoid Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem225a
shasum -a 256 -c source.sha256
lake exe cache get
lake build K225
printf '%s\n' 'import K225' '#print axioms K225.kourovka_2_25a' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — finiteness criterion, proof and formalization
- L. Fuchs — original question
- A. I. Kokorin — Notebook proposer and earlier work on systems of convex subgroups
- K. Iwasawa — description by convex subgroups and real characters
- A. I. Kokorin and V. M. Kopytov — relative convexity and construction of orders by conjugacy classes of jumps
- N. Ya. Medvedev and M. Lupini — examples with prescribed numbers of orders
- Lean and mathlib contributors — formal foundations
