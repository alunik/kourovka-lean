# Embedding ordered groups in pro-orderable groups

[Kourovka Notebook · 2.28](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=7) · [Proof sketch](../../docs/walkthroughs/2.28.md) · [December collection](../../docs/nilradical-v2/round-4.md)

## Result and scope

**Embedding.** Given a group G with a chosen bi-invariant total order, there exist a group H with a bi-invariant total order and an injective homomorphism G → H preserving strict inequalities.

**Extension on the same group.** For every bi-invariant partial order on H there is a bi-invariant total order on H containing all its comparisons.

There is no restriction on cardinality. The embedding and target may depend on the chosen order of G. Both left and right multiplication preserve every order under consideration.

## Statement review

Kokorin asks for a group embedding and refers to Problem 1.35 for the definition of pro-orderability. Lean also preserves any chosen two-sided total order on the source. It fixes the target before quantifying over all its two-sided partial orders and proves that each extends on that same group.

- [`K228.answer`](K228.lean#L18)

The [human statement decision](acceptance.json) of 13 December 2026 concerns the main theorem, `K228.answer`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Ohnishi’s 1950 criterion reduces order extension to an intersection property. Kopytov’s 1998 theorem gives the desired embedding for free groups via formal power series. Minassian embeds a restricted class in products of pro-orderable groups and shows that the product itself can fail to be pro-orderable. The sources checked through 13 December 2026 yielded no earlier general embedding theorem with the required target property.

See the [references](../../docs/walkthroughs/2.28.md#references) and the [scope of the search](../../docs/nilradical-v2/round-4.md#search-scope).

## Verification

The recorded clean build, frozen statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem228
shasum -a 256 -c source.sha256
lake exe cache get
lake build K228
printf '%s\n' 'import K228' '#print axioms K228.answer' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — general embedding, proof and formalization
- A. I. Kokorin — problem proposer
- M. Ohnishi — criterion using products of conjugates
- V. M. Kopytov — formal power series construction for free groups and earlier work on convex subgroups
- M. Lupini — related use of products of conjugates for Thompson’s group F′
- Lean and mathlib contributors — formal foundations
