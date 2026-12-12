# A word criterion for minimal mixed varieties

[Kourovka Notebook · 10.3](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=39) · [Proof sketch](../../docs/walkthroughs/10.3.md) · [December collection](../../docs/nilradical-v2/round-3.md)

## Result and scope

**Word solutions.** Write B ⊢ w if w lies in the normal closure of all instances of B obtained by substituting words for variables while fixing coefficients. Every model of B is a model of D exactly when a single substitution of words in the coefficients of B for those of D makes every word of D derivable from B.

**Minimality.** The class defined by B is minimal among nontrivial mixed varieties if and only if B does not derive x₀ and both conditions hold. Every finite system D without a word solution forces B ∪ D to derive x₀ when the coefficient names are kept disjoint. Every system whose finite subsystems have word solutions has one simultaneous word solution.

Lean proves the criterion for arbitrary sets of identities and coefficient names. The written proof also deduces that there are at most continuum many minimal mixed varieties.

## Statement review

Anashin allows a characterization by bases or by generating groups. Lean takes the first route. One interpretation of all coefficient names in each group must work for every variable assignment and every identity. Minimality compares the resulting classes of groups across all choices of coefficient names and excludes the trivial class.

- [`K103.kourovka_10_3`](K103/Theorem.lean#L86)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `K103.kourovka_10_3`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Anashin’s Theorem 2.1 and Remark 2.6 supply the free quotient, fresh variables and the treatment of intersections. His Theorem 2.7 covers classes admitting a finite group generator. Restricted unification and weak atomic compactness give precedents for the two tests. The search through 12 December 2026 found no earlier statement of this criterion for arbitrary mixed bases in the sources checked.

See the [references](../../docs/walkthroughs/10.3.md#references) and the [scope of the search](../../docs/nilradical-v2/round-3.md#search-scope).

## Verification

Two recorded builds gave matching theorem export hashes, and the definition comparison, axiom audit, Comparator, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem103
shasum -a 256 -c source.sha256
lake exe cache get
lake build K103
printf '%s\n' 'import K103' '#print axioms K103.kourovka_10_3' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — basis criterion, proof and formalization
- V. S. Anashin — problem proposer, free quotient and fresh variables, intersections and the case of a finite group generator
- F. Baader and W. Snyder — account of unification with restrictions on constants
- G. Fuhrken and W. Taylor — weak atomic compactness for relational structures
- Lean and mathlib contributors — formal foundations
