# Undecidability for groups acting freely on Λ-trees

[Kourovka Notebook · 13.41](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=71) · [Proof sketch](../../docs/walkthroughs/13.41.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**Common theory.** Let Λ range over linearly ordered abelian groups. The common elementary theory of all groups admitting a free isometric action without inversions on some Λ-tree is undecidable.

**Stronger written result.** There is a single countable group H with such an action for which every class of groups containing H has undecidable common elementary theory.

The tree and its ordered group of distances may depend on the acting group. Sentences use only the language of groups with equality. There is no finite generation assumption.

## Statement review

Lean proves that no computable predicate decides validity over all tree-free groups. It uses universal closure of group formulas and directly encodes halting by finite rules for program evaluation. The written proof uses a Diophantine representation theorem and separately shows that a countable group suffices.

- [`K1341.kourovka1341`](K1341/Theorem.lean#L38)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K1341.kourovka1341`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Nies encoded graphs using stable letters that can commute with noncommuting elements. Guirardel records why this cannot happen for a nonidentity element of a tree-free group. Decision results for individual torsion-free hyperbolic groups and for universal sentences in limit groups have different scopes. The sources checked through 14 December 2026 yielded no earlier solution to the common elementary theory problem.

See the [references](../../docs/walkthroughs/13.41.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean build, statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1341
shasum -a 256 -c source.sha256
lake exe cache get
lake build K1341
printf '%s\n' 'import K1341' '#print axioms K1341.kourovka1341' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, undecidability proof and formalization
- A. G. Myasnikov and V. N. Remeslennikov — Notebook problem proposers
- O. Kharlampovich — additional proposer credited by Group World
- A. Nies — earlier use of a cyclic centralizer to encode integers
- M. Davis, H. Putnam, J. Robinson and Yu. Matiyasevich — Diophantine representation theorem used in the written proof
- Lean and mathlib contributors — formal foundations and the halting theorem
