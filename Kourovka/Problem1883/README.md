# Infinite generating sets of unbounded width

[Kourovka Notebook · 18.83 and 16.88](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=134) · [Proof sketch](../../docs/walkthroughs/18.83.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Theorem.** For every countably infinite group G there is an infinite generating set S such that, for every natural number n, some element of G cannot be written as a product of at most n elements of S and their inverses.

**Consequence for 16.88.** No countably infinite group has finite width with respect to every generating set.

The theorem gives a negative answer to Poizat’s 18.83. The same generating set gives a negative answer to Bergman’s 16.88, submitted by Tolstykh.

## Statement review

Lean requires the same set S to be infinite, to generate the entire group and to miss an element in each ball (S ∪ S⁻¹ ∪ {1})ⁿ. Inserting the identity accounts for words shorter than n. Forgetting that S is infinite gives the consequence for 16.88 directly.

- [`Poizat.kourovka_18_83`](Poizat.lean#L11)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Poizat.kourovka_18_83`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Filali, Lutsenko and Protasov’s result on group ideals gives the finitely generated case. Khelif treated countably infinite subgroups of compact groups. Jarnevic, Osin and Oyakawa obtained unbounded Cayley graphs for countable groups without nontrivial mixed identities. The search through 12 December 2026 found no earlier resolution for all countably infinite groups.

See the [references](../../docs/walkthroughs/18.83.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded builds produced identical theorem exports, accepted by the ordinary and paranoid Lean kernels and Nanoda, and the statement passed Comparator. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem1883
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Poizat' '#print axioms Poizat.kourovka_18_83' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — general proof and formalization
- B. Poizat — proposer of 18.83
- G. M. Bergman and V. Tolstykh — question and submission of 16.88 respectively
- M. Filali, Ie. Lutsenko and I. V. Protasov — prior result implying the finitely generated case
- A. Khelif — compactness argument, reproduced by F. Le Maître and P. Wesolek
- B. H. Neumann — covering lemma
- A. Jarnevic, D. Osin and K. Oyakawa — unbounded Cayley graphs for countable groups without nontrivial mixed identities
- Lean and mathlib contributors — formal foundations
