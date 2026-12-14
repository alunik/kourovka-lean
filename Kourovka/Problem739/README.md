# An arithmetic test for Mennicke’s presentation

[Kourovka Notebook · 7.39(a,b)](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=25) · [Proof sketch](../../docs/walkthroughs/7.39.md) · [December collection](../../docs/nilradical-v2/round-5.md)

## Result and scope

**The presentation.** For a prime p and a nonzero residue s modulo p, put t = 2/s modulo p. Let G have generators a, b and relations aᵖ = b² = (ab)³ = (aˢbaᵗb)² = 1. Let N be the kernel of the map to PSL₂(p) given by a acting as x ↦ x + 1 and b as x ↦ −1/x.

**Part (a).** N/[N,N] is finite for every nonzero s exactly when p is 2, 3 or 5. For every prime p ≥ 7 the parameter s = 1 gives infinite abelianization.

**Part (b).** On arrays y indexed by ordered pairs of projective points, let A and B act by inverse substitution from the two generators. Put R = AB and W = AˢBAᵗB. Let M send y to the four blocks (1+B)y, (1+R+R²)Ay, (1+W)(Aˢ+AˢBAᵗ)y and the entries y(∞,u) for all u. Then N/[N,N] is finite exactly when det(MᵀM) ≠ 0.

The only restriction on the integer parameter σ is that p does not divide it. The test uses s = σ modulo p and all (p+1)² ordered pairs, including the diagonal. Its size grows with p.

## Statement review

Lean uses the kernel of the concrete permutation action on the projective line. The written proof identifies its image with PSL₂(p). Lean proves the exact prime list and the integrality and nonvanishing criterion for the full matrix. The numerical checks at 41 and the bound on the moduli needed for a congruence test are separate from the formal theorem.

- [`K739.exact_result`](K739/Exact.lean#L8)

The [human statement decision](acceptance.json) of 14 December 2026 concerns the main theorem, `K739.exact_result`. The [source manifest](source.sha256) fixes the reviewed files.

## Prior work

At s = 1 the extra relation is redundant, so the large-prime obstruction follows from classical triangle group theory. Sunday already gives a sufficient special parameter. Finite-index homology formulas and known representation decompositions also yield rank tests of comparable size. The sources checked through 14 December 2026 yielded no earlier statement of this explicit normalized system for all s.

See the [references](../../docs/walkthroughs/7.39.md#references) and the [scope of the search](../../docs/nilradical-v2/round-5.md#search-scope).

## Verification

The recorded clean build, statement comparison, axiom audit, default and paranoid Lean kernel replays and Nanoda check passed. See the [proof checks and axiom output](verification.json).

This directory is a standalone Lake project. To check the files and build the proof, run these commands from the repository root.

```sh
cd Kourovka/Problem739
shasum -a 256 -c source.sha256
lake exe cache get
lake build K739
printf '%s\n' 'import K739' '#print axioms K739.exact_result' | lake env lean --stdin
```

The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- Nilradical v2.0.0 — explicit criterion, direct proof and formalization
- J. Mennicke — problem proposer
- H. Behr, J. Mennicke and J. G. Sunday — earlier presentations of the projective group
- F. Grunewald, H. Helling and J. Mennicke — triangle group kernel and imaginary quadratic cases
- D. Matei and A. I. Suciu — finite-index homology formulas
- G. Heide, J. Saxl, P. H. Tiep and A. E. Zalesski — constituents of the Steinberg square
- L. Long, R. Plaza, P. Sin and Q. Xiang — decomposition of the representation on distinct ordered pairs
- Lean and mathlib contributors — formal foundations
