# A group that cannot act faithfully on a finitely generated metabelian group

[Kourovka Notebook · 5.5](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=16) · [Proof sketch](../../docs/walkthroughs/5.5.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Counterexample.** There exists a finitely generated abelian-by-polycyclic group G such that every homomorphism G → Aut(M) fails to be injective for every finitely generated metabelian group M.

**Construction.** The quotient is an extension of the integral Heisenberg group by an infinite cyclic group. A single module generator and two elements of the quotient generate the split extension G.

The quotient is itself polycyclic, which suffices for the polycyclic-by-finite question. Lean checks the obstruction and a generating set of three elements.

## Statement review

Wehrfritz asks for an embedding for each group in the stated class. Lean fixes one finitely generated G before quantifying over all finitely generated M with abelian commutator subgroup. A surjection with abelian kernel and successive cyclic factors in the quotient places G in the required class. The obstruction applies to every homomorphism into the full automorphism group.

- [`K55.wehrfritz`](K55.lean#L18)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K55.wehrfritz`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Wehrfritz related these automorphism groups to semilinear groups and proved positive results for special modules. His earlier example obstructing linear representations still admits a faithful semilinear action. Strebel used a three-term Heisenberg relation, and Groves and Strebel used a hyperbolic matrix for a central action. Here an automorphism of the Heisenberg group moves the relation through infinitely many directions. The search through 12 December 2026 found no earlier resolution in the sources checked.

See the [references](../../docs/walkthroughs/5.5.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

The recorded clean build, statement comparison, axiom audit and both Lean kernel checks passed, and Nanoda checked 72,327 declarations. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem55
shasum -a 256 -c source.sha256
lake exe cache get
lake build K55
printf '%s\n' 'import K55' '#print axioms K55.wehrfritz' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — counterexample, proof and formalization
- B. A. F. Wehrfritz — problem proposer, semilinear comparison and earlier embedding results
- R. Strebel — cyclic Heisenberg module with a three-term relation and scalar central action
- J. R. J. Groves and R. Strebel — related module constructions for generalized Heisenberg groups
- Lean and mathlib contributors — formal foundations
