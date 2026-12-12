# Cosets among products with two representations

[Kourovka Notebook · 19.26](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=144) · [Proof sketch](../../docs/walkthroughs/19.26.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Theorem.** Let A and B be finite subsets of a group G, each of size at least two. Let D consist of the elements represented by at least two different ordered pairs in A × B under multiplication. If m is the maximum of 2 and the sizes of all left cosets gH with H ≤ G and gH ⊆ D, then 2(|A| + |B|) ≤ |AB| + |D| + 2m.

Arbitrary groups, including infinite and nonabelian groups. The subgroup need not be normal, and the bound uses m = 2 when D is empty.

## Statement review

Lean counts ordered pairs in A × B for each product and proves the doubled inequality for every integer upper bound m ≥ 2 on eligible coset sizes. Multiplication by g identifies H with gH, which is finite whenever it lies in D. Taking the least such bound gives the printed maximum, including the empty case.

- [`Hamidoune.kourovka_19_26`](Hamidoune.lean#L15)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Hamidoune.kourovka_19_26`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Grynkiewicz proved the abelian case. Dicks and Ivanov obtained a general estimate using subgroup orders in the ambient group. The proof here keeps the original set of repeated products fixed throughout the argument. The search found no earlier full proof, although the 2013 Dicks–Serra article was available only through its abstract and bibliographic record.

See the [references](../../docs/walkthroughs/19.26.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded theorem exports agreed across three builds, passed both Lean kernel checks and Nanoda, and matched the reference statement under Comparator. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1926
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Hamidoune' '#print axioms Hamidoune.kourovka_19_26' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — proof and formalization
- Y. O. Hamidoune — problem proposer
- W. Dicks — communication to the Notebook
- W. Dicks and O. Serra — published formulation of the problem
- J. H. B. Kemperman — product and multiplicity bounds
- W. Dicks and S. V. Ivanov — paired transformations and deletion arguments
- D. J. Grynkiewicz — abelian theorem
- Lean and mathlib contributors — formal foundations
