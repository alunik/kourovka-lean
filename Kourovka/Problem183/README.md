# A product of central-by-finite groups with no metabelian subgroup of finite index

[Kourovka Notebook · 18.3](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=125) · [Proof sketch](../../docs/walkthroughs/18.3.md) · [December collection](../../docs/nilradical-v2/README.md)

## Result and scope

**Counterexample.** There are a group G and subgroups A and B with G = AB such that Z(A) and Z(B) have finite index in their respective factors and the derived group of every finite-index subgroup of G is nonabelian.

**Construction.** The example has B abelian and [A : Z(A)] ≤ 25. In each subgroup H of finite index there are x, y, z in H such that [x,y] and [x,z] do not commute.

The Lean theorem excludes every metabelian subgroup of finite index, including nonnormal ones. The bound of 25 follows from the construction. The separate question in 7.55 asks about solubility up to finite index for more general factors.

## Statement review

Lean requires each g in G to equal a single product ab with a in A and b in B. It takes each centre inside its own factor. For every finite-index subgroup H it excludes commutativity of the derived subgroup of H, which rules out the requested normal metabelian subgroup in particular.

- [`Amberg.kourovka_18_3`](Amberg/Notebook.lean#L8)

The [human statement decision](acceptance.json) of 12 December 2026 concerns the main theorem, `Amberg.kourovka_18_3`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

Itô’s theorem covers two abelian factors. Chernikov proved solubility up to finite index for central-by-finite factors. Sysak and Wilson obtained positive results for linear and residually finite ambient groups respectively. The search through 12 December 2026 found no earlier resolution of Amberg’s unrestricted question.

See the [references](../../docs/walkthroughs/18.3.md#references) and the [scope of the search](../../docs/nilradical-v2/README.md#search-scope).

## Verification

The theorem exports from three builds agreed, and both Lean kernel checks, Nanoda and comparison with an independent statement passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem183
shasum -a 256 -c source.sha256
lake exe cache get
lake build
printf '%s\n' 'import Amberg' '#print axioms Amberg.kourovka_18_3' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — construction, proof and formalization
- B. Amberg — problem proposer
- N. Itô — theorem for two abelian factors
- N. S. Chernikov — solubility up to finite index
- D. I. Zaitsev — results on products with one abelian factor
- Y. P. Sysak and J. S. Wilson — results under additional hypotheses on the ambient group
- S. Eberhard and P. Shumyatsky — related tensor construction for nilpotency class
- Lean and mathlib contributors — formal foundations
