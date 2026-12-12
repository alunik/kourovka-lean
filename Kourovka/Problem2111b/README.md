# Finitary permutations and images of ultraproducts

[Kourovka Notebook · 21.11(b)](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=180) · [Proof sketch](../../docs/walkthroughs/21.11b.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Negative answer.** Let U be a nonprincipal ultrafilter on a countable set I, and let Gᵢ be arbitrary groups for i in I. For every infinite set X, there is no surjective group homomorphism from the ultraproduct of the Gᵢ modulo U onto the finitary symmetric group of X.

All of part (b), also Bergman’s Question 18(ii). Part (a) on infinite finitely generated groups of finite exponent is separate.

## Statement review

Lean uses tuples modulo equality on a set in U. Multiplicativity on representatives gives a group homomorphism, and equality of its range with the finite-support permutations gives exactly the required image. A separate Lean proof checks equivalence with a surjection from the usual quotient group onto the finitary subgroup.

- [`Bergman.kourovka_21_11b`](Bergman.lean#L226)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Bergman.kourovka_21_11b`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Bergman’s obstruction requires an element with an infinite orbit. Corson rules out a restricted direct sum of symmetric groups preserving fixed blocks. The full finitary symmetric group can exchange points across blocks, and its alternating subgroup prevents the residual bounded torsion argument of Conner, Corson and Kent. The sources checked yielded no earlier solution of part (b).

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/21.11b.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded checks include matching independent exports, Lean kernel replay, Nanoda and a restricted statement comparison, with only the three standard axioms. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem2111b
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Bergman' '#print axioms Bergman.kourovka_21_11b' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and formalization
- G. M. Bergman — problem proposer and earlier infinite-orbit obstruction
- S. M. Corson — diagonal construction for equations in ultraproduct images
- Lean and mathlib contributors — formal foundations
