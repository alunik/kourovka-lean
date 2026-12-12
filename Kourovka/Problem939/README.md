# Prescribing the number of orbits on a power set

[Kourovka Notebook · 9.39](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=35) · [Proof sketch](../../docs/walkthroughs/9.39.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Orbit count.** Let Ω be countably infinite and let m be any cardinal between ℵ₀ and the continuum, inclusive. There is a subgroup G of Sym(Ω) whose action on the power set of Ω by direct images has exactly m orbits.

The result uses choice. It holds independently of the continuum hypothesis and requires no assumption of Martin’s axiom. It prescribes the number of orbits, leaving the choice of representatives to the construction.

## Statement review

Lean quantifies over every countably infinite base and both inclusive cardinal bounds. It counts equivalence classes of all subsets. A separate formal check identifies these classes with the distinct orbits under direct images, including the orbits of finite and cofinite sets.

- [`Neumann.kourovka_9_39`](Neumann.lean#L26)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Neumann.kourovka_9_39`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

The full symmetric group and the trivial group give the endpoints. Läuchli and Neumann obtained ℵ₁, and Ramsay’s successor result gives the same count on a countable base. Shelah and Thomas also prescribe representatives modulo finite sets under Martin’s axiom. The search through 12 December 2026 found no earlier general orbit count in ZFC. Some older papers were available only through previews and later accounts.

See the [references](../../docs/walkthroughs/9.39.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The recorded builds yielded matching theorem exports, and the statement comparison, three-axiom audit, Lean kernel checks, separate orbit interpretation and Nanoda replay all passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem939
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Neumann' '#print axioms Neumann.kourovka_9_39' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- P. M. Neumann — problem proposer
- H. Läuchli and P. M. Neumann — the first uncountable orbit count
- S. Shelah and S. Thomas — conditional solution and earlier use of ideal stabilizers
- D. Ramsay — successor cardinals for bases of arbitrary infinite size
- A. Kwela and J. Tryba — homogeneity of ideals and their Fubini products
- J. de Jesús Pelayo Gómez — related increasing hierarchy of ideals
- I. Farah and S. Shelah — more general embeddings into ultraproducts of finite orders
- Lean and mathlib contributors — formal foundations
