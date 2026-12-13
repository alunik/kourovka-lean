# Generators for the stabilizer of an integer polynomial

[Kourovka Notebook · 17.15](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=113) · [Proof sketch](../../docs/walkthroughs/17.15.md) · [December collection](../../docs/nilradical-v2/round-4.md)

## Result and scope

**Generators.** For every f in ℤ[X₁,…,Xₙ], a finite program specifies a possibly infinite family of distinct nonidentity substitutions generating the full group of ring automorphisms fixing f. It decides membership in the family given a substitution and its inverse.

**Normal form.** A generator has level j when j + 2 is the least modulus on whose points it acts nontrivially. Each level is finite. Every stabilizer element has a unique finite word of strictly increasing levels, computable from its images and inverse images of the variables.

**Congruence subgroups.** For every b ≥ 0, the words using only levels ≥ b represent exactly the stabilizer elements acting trivially on points modulo each of 2,…,b + 1.

The output is a finite description of an effective family. Even the stabilizer of X in ℤ[X,Y] has no finite generating set. The factorization procedure takes paired forward and inverse substitutions.

## Statement review

Bardakov asks for generators of the largest subgroup fixing f itself. The theorem K1715.bardakov identifies that subgroup in the full ring automorphism group. The companion theorems verify concrete functions on finite lists of terms, including the generator output, membership test and factorization algorithm.

- [`K1715.bardakov`](K1715/Answer.lean#L220)
- [`K1715.run_spec`](K1715/Answer.lean#L204)
- [`K1715.letter_spec`](K1715/Answer.lean#L65)
- [`K1715.factor_spec`](K1715/Answer.lean#L128)
- [`K1715.generator_spec`](K1715/Answer.lean#L143)
- [`K1715.tail_spec`](K1715/Answer.lean#L161)

The [human statement decision](acceptance.json) of 13 December 2026 concerns the main theorem, `K1715.bardakov`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Gao, Jackson and Seward obtained unique finite products along residual chains. Anders and Schweitzer describe how to insert a missing representative in a finite permutation group. Here each successive input gets its final word even while later inputs can still add generators at earlier levels. The search through 13 December 2026 found no earlier uniform construction with these guarantees for every integer polynomial.

See the [references](../../docs/walkthroughs/17.15.md#references) and the [scope of the search](../../docs/nilradical-v2/round-4.md#search-scope).

## Verification

The recorded builds and comparison checked the mathematical statement, and the separate export including the program specifications passed the axiom audit, both Lean kernel replays and Nanoda. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1715
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1715
printf '%s\n' 'import K1715' '#print axioms K1715.bardakov' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — effective construction, proof and formalization
- V. G. Bardakov — problem proposer
- S. Gao, S. Jackson and B. Seward — exhaustive products of successive transversals
- M. Anders and P. Schweitzer — insertion by sifting in finite permutation groups
- G. Cooperman and S. H. Murray — computation with subgroup chains
- R. Gilmer — classical description of one-variable polynomial automorphisms
- Lean and mathlib contributors — formal foundations
