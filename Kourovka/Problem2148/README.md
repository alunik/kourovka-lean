# A homogeneous quasimorphism on a group without a free subgroup of rank two

[Kourovka Notebook · 21.48](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=185) · [Proof sketch](../../docs/walkthroughs/21.48.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Counterexample.** There is a group G containing no copy of F₂ and a function q from G to ℝ such that |q(xy) − q(x) − q(y)| is uniformly bounded, q(xⁿ) = nq(x) for every integer n, q is unbounded above and q(xy) ≠ q(x) + q(y) for some x, y.

**Construction.** The written proof gives a quotient of F₂ × ℤ with a central element z of infinite order. Some positive power of z belongs to the commutator subgroup, and q(z) = 1.

Lean proves the existence of the group and the quasimorphism with all the required properties. The written construction also exhibits three generators and the distinguished central element.

## Statement review

Lean excludes every injective homomorphism from the free group on two generators. Any nonabelian free subgroup would contain such a pair. For one function on the same group, Lean gives a single defect bound, the integer power identity expressing additivity on each cyclic subgroup, arbitrarily large positive values and a pair witnessing failure of additivity.

- [`K2148.kourovka_21_48`](K2148/Solution.lean#L51)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K2148.kourovka_21_48`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Fournier-Facio and Rangarajan discussed this question in 2023. Calegari proved vanishing of stable commutator length for groups satisfying a common law. In Fournier-Facio’s later construction the subgroup without free pairs has vanishing stable commutator length. Here a central power retains positive stable commutator length. The search through 12 December 2026 found no earlier complete answer in the sources checked.

See the [references](../../docs/walkthroughs/21.48.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

Two clean builds gave matching objects and theorem statements, and a separate build passed statement comparison, the axiom audit, both Lean kernel checks, Nanoda and Comparator. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2148
shasum -a 256 -c source.sha256
lake exe cache get
lake build K2148
printf '%s\n' 'import K2148' '#print axioms K2148.kourovka_21_48' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — counterexample, proof and formalization
- F. Fournier-Facio — problem proposer and earlier use of successive fillings to eliminate free pairs
- F. Fournier-Facio and B. Rangarajan — earlier formulation of the question
- R. Brooks and C. Bavard — counting quasimorphisms and stable commutator length duality, respectively
- M. Hull and D. Osin — separating cosets and bounds on triangle sums
- D. Osin — peripheral fillings and the use of minimal diagrams
- A. Minasyan and D. Osin — special elements used in the written proof
- F. Fournier-Facio, G. Mangioni and A. Sisto — quotient extensions and uniform defect bounds in directed unions
- Lean and mathlib contributors — formal foundations
