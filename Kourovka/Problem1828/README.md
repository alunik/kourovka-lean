# One generator for each nonempty subformation

[Kourovka Notebook · 18.28](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=127) · [Proof sketch](../../docs/walkthroughs/18.28.md) · [December collection](../../docs/nilradical-v2/round-4.md)

## Result and scope

**Single generation.** Let G be a finite group and let C be a formation contained in form(G). There is a finite group H with C = form(H) if and only if C is nonempty.

**Identities.** The same conclusion holds for any formation C of finite groups satisfying all the group identities of a fixed finite group G.

**Chain condition.** Among the finite groups satisfying those identities there is no infinite strictly increasing sequence of nonempty formations.

The result covers ordinary formations, with closure under quotients and finite subdirect products. The single generator is a finite group. It can be noncyclic.

## Statement review

Lean quantifies over every finite G and every formation C contained in form(G). The witness H generates all of C. The equivalence with nonemptiness covers both conventions for the empty class. The formal proof also establishes the identity formulation and the chain condition without assuming closure under subgroups.

- [`K1828.kourovka_18_28`](K1828/Theorem.lean#L75)
- [`K1828.single_of_identities`](K1828/Theorem.lean#L59)
- [`K1828.noChain`](K1828/Theorem.lean#L35)

The [human statement decision](acceptance.json) of 13 December 2026 concerns the main theorem, `K1828.kourovka_18_28`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Bryant, Bryce and Hartley proved finiteness in the soluble case. Lin and Di Siena obtained single generation for particular families. Aichinger and Mayr’s chain theorem uses arbitrary substitutions. Here it suffices to identify variables while retaining every input. The search through 13 December 2026 found no earlier general answer for nonempty ordinary subformations.

See the [references](../../docs/walkthroughs/18.28.md#references) and the [scope of the search](../../docs/nilradical-v2/round-4.md#search-scope).

## Verification

The recorded builds gave matching proof exports, the main statement passed comparison, and the axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1828
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1828
printf '%s\n' 'import K1828' '#print axioms K1828.kourovka_18_28' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — general chain condition, single generation and formalization
- V. P. Burichenko — problem proposer and classification of an infinite subformation lattice
- R. M. Bryant, R. A. Bryce and B. Hartley — finiteness for soluble generators
- C. Lin and G. B. Di Siena — single generation in special cases
- G. Higman — subsequence theorem
- E. Aichinger, P. Mayr and R. McKenzie — order on tuples and lexicographic substitutions
- E. Aichinger and P. Mayr — related chain condition for clonoids
- G. Xue, J. Yang and R. Yao — successive evaluation subgroups for word functions
- Lean and mathlib contributors — formal foundations
