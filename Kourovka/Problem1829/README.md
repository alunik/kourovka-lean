# Abnormal products force a formation

[Kourovka Notebook · 18.29](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=127) · [Proof sketch](../../docs/walkthroughs/18.29.md) · [December collection](../../docs/nilradical-v2/round-4.md)

## Result and scope

**Theorem.** Let F be a Fitting class of finite soluble groups. Suppose G belongs to F whenever G is soluble and G = AB for two abnormal subgroups A and B of G belonging to F. Then F is closed under homomorphic images and finite subdirect products.

**Membership criterion.** The primes dividing orders of members of F split into blocks. A finite soluble group belongs to F exactly when its order uses only these primes and, for any primes p and q in different blocks, every p-element commutes with every q-element.

**Consequence.** Every subgroup of a member of F belongs to F.

The product AB is setwise. Both factors must be abnormal in G, with no condition on their indices. The theorem and the subgroup and membership results are proved in Lean.

## Statement review

Lean requires a finite soluble group to be the setwise product of two abnormal members of the class. It expresses abnormality by testing every subgroup containing H and gHg⁻¹. The conclusion gives closure under surjective images and under passing from G/N and G/M to G/(N ∩ M), which yields finite subdirect closure by iteration.

- [`K1829.kourovka_18_29`](K1829/Theorem.lean#L20)
- [`K1829.mem_iff_clean`](K1829/Theorem.lean#L11)
- [`K1829.hereditary`](K1829/Theorem.lean#L15)

The [human statement decision](acceptance.json) of 13 December 2026 concerns the main theorem, `K1829.kourovka_18_29`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Vasil’ev’s 1999 summary states the open question and gives the prime partition for Fitting formations. Bryce’s projection argument uses subdirect closure. Henriksson’s December 2026 draft on 14.29 assumes a condition on the intersection in every factorization by two members. The search through 13 December 2026 found no earlier derivation of formation from the abnormal-product hypothesis in the sources checked.

See the [references](../../docs/walkthroughs/18.29.md#references) and the [scope of the search](../../docs/nilradical-v2/round-4.md#search-scope).

## Verification

The recorded clean build and axiom audits passed, and the main theorem passed statement comparison, both Lean kernel checks and Nanoda. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1829
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1829
printf '%s\n' 'import K1829' '#print axioms K1829.kourovka_18_29' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and formalization
- A. F. Vasil’ev — problem proposer and earlier classification for Fitting formations
- B. Hartley and F. P. Lockett — prime-power inclusion and cancellation results
- R. A. Bryce and J. Cossey — earlier results on Fitting classes
- R. A. Bryce — projection and induction of actions under subdirect closure
- A. Henriksson — related graph, prime partition and maximal subgroup arguments for 14.29
- Lean and mathlib contributors — formal foundations
