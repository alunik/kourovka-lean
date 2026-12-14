# A self-similar action of the two-variable Nottingham group

[Kourovka Notebook · 20.111](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=175) · [Proof sketch](../../docs/walkthroughs/20.111.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**The group.** Let G consist of all substitutions (x + f, y + g) over 𝔽₃, where f and g are formal power series in x and y with no terms of degree below two. Finite truncations separate the elements of G.

**Normal subgroups.** G is infinite. For every subgroup H of finite index in G, each nontrivial normal subgroup of H has finite index in H.

**Tree action.** G has a faithful action on the rooted tree of finite words over 𝔽₃. The action is transitive on the first level and every section at every vertex is induced by an element of G.

**Nonlinearity.** For every field F and every finite dimension n, each homomorphism from G to GLₙ(F) has nontrivial kernel.

The example uses all formal series and is uncountable. The assertions about subgroups and representations are abstract, with no assumption of closedness or continuity.

## Statement review

The proof gives one group for all four requirements and uses the same group in every field universe. For each element and input letter, Lean supplies an output letter and one group element acting on every possible suffix. Iterating this rule gives sections at all vertices. The action laws give inverses and the kernel is trivial. Hereditary just infiniteness covers arbitrary finite-index subgroups and their arbitrary nontrivial normal subgroups.

- [`K20111.kourovka_20_111`](K20111/Theorem.lean#L14)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K20111.kourovka_20_111`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Veronelli’s theorem and results of Nikolov and Segal already yield abstract hereditary just infiniteness here. The classical one-variable Nottingham group embeds by acting on one coordinate, so its known nonlinearity also applies. Genevois, Lonjou and Urech use trees of blowups for an action of birational maps by almost automorphisms. The sources checked through 14 December 2026 yielded no earlier example combining all four properties with a faithful rooted-tree action closed under sections.

See the [references](../../docs/walkthroughs/20.111.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean build, frozen statement comparison, axiom audit, both Lean kernel checks and Nanoda passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem20111
shasum -a 256 -c source.sha256
lake exe cache get
lake build K20111
printf '%s\n' 'import K20111' '#print axioms K20111.kourovka_20_111' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — tree action, proof and formalization
- M. Vannacci — problem proposer
- D. Veronelli — generalized Nottingham groups and profinite hereditary just infiniteness
- N. Nikolov and D. Segal — results on abstract subgroups of profinite groups
- R. Camina and M. Ershov — prior work on nonlinearity of the classical Nottingham group
- A. Genevois, A. Lonjou and C. Urech — geometric precedent using trees of blowups
- Lean and mathlib contributors — formal foundations
