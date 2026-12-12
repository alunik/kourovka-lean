import K2148.Overlap

/-! Bounds on nearest-point projections using thin triangles. -/

namespace K2148.Cay

variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {D R : ℕ}

/-- A point near the segment from a vertex to its nearest point that is also
near the coset must be near the nearest point itself. -/
private theorem near_end {U : G ⧸ H} {a x z t : G}
    (hx : X.Nearest a U x) (ht : X.Between x a t) :
    X.d x z ≤ 2 * X.d z t + X.dist z U := by
  have h1 := X.dist_tri a t U
  have h2 := X.dist_tri t z U
  have h3 := X.tri x t z
  have hm := hx.2
  unfold Between at ht
  rw [X.symm t a, X.symm x a] at ht
  rw [X.symm t z] at h2 h3
  omega

/-- A long projection forces the original geodesic interval to come close
to the coset, near its projected starting point. -/
theorem near_projection (ht : X.Thin D) (hc : X.Convex H R) {U : G ⧸ H} {a b x y : G}
    (hx : X.Nearest a U x) (hy : X.Nearest b U y)
    (hxy : 2 * (R + 4 * D + 1) ≤ X.d x y) :
    ∃ u, X.Between a b u ∧ X.d x u ≤ R + 6 * D + 1 ∧ X.dist u U ≤ R + 2 * D := by
  obtain ⟨z, hxz, hzy⟩ := X.split x y (R + 4 * D + 1) (by omega)
  have hz := hc U x y z hx.1 hy.1 hzy
  obtain ⟨t, hside, hd⟩ := ht x y a z hzy
  rcases hside with hxa | hay
  · have := near_end (z := z) hx hxa
    omega
  obtain ⟨u, hside, hu⟩ := ht a y b t hay
  have hzu := X.tri z t u
  rcases hside with hab | hby
  · refine ⟨u, hab, ?_, ?_⟩
    · have := X.tri x z u
      omega
    · have := X.dist_tri u z U
      rw [X.symm u z] at this
      omega
  · have hyb : X.Between y b u := by
      unfold Between at hby ⊢
      rw [X.symm y u, X.symm u b, X.symm y b, Nat.add_comm]
      exact hby
    have := near_end (z := z) hy hyb
    rw [X.symm y z] at this
    omega

/-- Any shortcut edge avoiding the designated coset has bounded projection
there. An original edge is short, while an edge in a different coset uses
the bounded intersection of two coset neighborhoods. -/
theorem projection_step (hp : X.Proper) (ht : X.Thin D) (hc : X.Convex H R)
    (hs : X.Shortcuts Y H)
    (hm : ∀ g : G, g ∉ H → Set.Finite {h : G | h ∈ H ∧ g⁻¹ * h * g ∈ H}) :
    ∃ W : ℕ, ∀ (U : G ⧸ H) (a b x y : G), X.Nearest a U x → X.Nearest b U y →
      Y.d a b ≤ 1 → ¬ (At U a ∧ At U b) → X.d x y ≤ W := by
  obtain ⟨T, hT⟩ := bounded_overlap hp hm (R + 2 * D)
  refine ⟨2 * (R + 6 * D + 1) + T + 2, ?_⟩
  intro U a b x y hx hy hab hne
  by_cases hxy : 2 * (R + 4 * D + 1) ≤ X.d x y
  · obtain ⟨u, hu, hxu, huU⟩ := near_projection ht hc hx hy hxy
    obtain ⟨v, hv, hyv, hvU⟩ := near_projection ht hc hy hx (by rwa [X.symm y x])
    have huv : X.d u v ≤ T + 2 := by
      rcases (hs a b).mp hab with hshort | hcoset
      · unfold Between at hu hv
        have h := X.tri u a v
        rw [X.symm u a, X.symm a v] at h
        rw [X.symm b a] at hv
        omega
      · let V := (QuotientGroup.mk b : G ⧸ H)
        have ha : At V a := hcoset
        have hb : At V b := rfl
        have hUV : U ≠ V := by
          intro he
          exact hne ⟨ha.trans he.symm, hb.trans he.symm⟩
        have h1 := hc V a b u ha hb hu
        have h2 := hc V b a v hb ha hv
        exact (hT U V hUV u v huU (by omega) hvU (by omega)).trans (by omega)
    have := X.tri x u v
    have := X.tri x v y
    rw [X.symm v y] at this
    omega
  · omega

end K2148.Cay
