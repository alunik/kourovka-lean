# A topological group that cannot embed in any topological ring

[Kourovka Notebook · 10.8](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=39) · [Proof sketch](../../docs/walkthroughs/10.8.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Non-embedding.** There is a Hausdorff topological group G with no topological embedding into the multiplicative semigroup of any topological ring.

**The obstruction.** One can choose a central element c ≠ 1 in G such that f(c) belongs to every neighbourhood of f(1) for every continuous multiplicative map f into a topological ring. In a Hausdorff ring this gives f(c) = f(1).

The same group works for all rings, including nonunital rings and rings with no separation axiom. Multiplication in the target must be jointly continuous. The map need only preserve multiplication.

## Statement review

Lean constructs a Hausdorff topological group and rules out every multiplicative map that induces an embedding. The target may even lack associativity. The proof establishes the neighbourhood obstruction directly, from which equality in a Hausdorff target follows.

- [`K108.kourovka_10_8`](Obstruction.lean#L15)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K108.kourovka_10_8`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Arnautov and Mikhalëv gave positive embedding results under extra hypotheses. Their earlier obstruction concerned a semigroup. Dahmen and Hofmann treat weakly complete algebras, and Dobrowolski treats a particular group action. The sources checked yielded no earlier obstruction for groups against arbitrary topological rings.

We found no earlier complete solution in the sources checked through 12 December 2026.

See the [references](../../docs/walkthroughs/10.8.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded checks include matching proof exports from three builds, Lean and Nanoda replay, an axiom audit and comparison with a separate statement. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem108
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Obstruction' '#print axioms K108.kourovka_10_8' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and Lean formalization
- V. I. Arnautov and A. V. Mikhalëv — problem proposers and earlier embedding results
- K.-H. Neeb — exposition of the Heisenberg group with the strong unitary action
- J. Dobrowolski — earlier telescoping argument for a permutation action
- M. Kinyon and J. Urban — connection to Dobrowolski’s argument and explanation of its limits
- Lean and mathlib contributors — formal foundations
