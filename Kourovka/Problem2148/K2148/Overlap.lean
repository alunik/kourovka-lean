import K2148.Metric
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Group

/-! Almost malnormality bounds the intersection of neighborhoods of distinct cosets. -/

namespace K2148.Cay

variable {G : Type} [Group G] {X : Cay G} {H : Subgroup G}

/-- Fix the two displacements between cosets. Relative to one solution, every
other solution differs by an element of a finite conjugate intersection. -/
private theorem finite_connectors
    (hm : ∀ g : G, g ∉ H → Set.Finite {h : G | h ∈ H ∧ g⁻¹ * h * g ∈ H})
    (k l : G) : Set.Finite {h : G | l ∉ H ∧ h ∈ H ∧ k⁻¹ * h * l ∈ H} := by
  by_cases he : ∃ h : G, l ∉ H ∧ h ∈ H ∧ k⁻¹ * h * l ∈ H
  · obtain ⟨a, hl, ha, hka⟩ := he
    apply ((hm l hl).image (fun t => a * t)).subset
    rintro h ⟨_, hh, hkh⟩
    refine ⟨a⁻¹ * h, ⟨H.mul_mem (H.inv_mem ha) hh, ?_⟩, mul_inv_cancel_left _ _⟩
    have eq : l⁻¹ * (a⁻¹ * h) * l = (k⁻¹ * a * l)⁻¹ * (k⁻¹ * h * l) := by group
    rw [eq]
    exact H.mul_mem (H.inv_mem hka) hkh
  · exact (Set.finite_empty (α := G)).subset (fun h hh => (he ⟨h, hh⟩).elim)

private theorem bounded_connectors (hp : X.Proper)
    (hm : ∀ g : G, g ∉ H → Set.Finite {h : G | h ∈ H ∧ g⁻¹ * h * g ∈ H})
    (s : ℕ) :
    ∃ T : ℕ, ∀ (U V : G ⧸ H), U ≠ V → ∀ (a b c d : G),
      At U a → At U b → At V c → At V d → X.d a c ≤ s → X.d b d ≤ s → X.d a b ≤ T := by
  let B : Set G := {g | X.d 1 g ≤ s}
  have hB : B.Finite := hp 1 s
  let F : Set G := ⋃ k ∈ B, ⋃ l ∈ B, {h | l ∉ H ∧ h ∈ H ∧ k⁻¹ * h * l ∈ H}
  have hF : F.Finite := hB.biUnion fun k _ => hB.biUnion fun l _ => finite_connectors hm k l
  obtain ⟨T, hT⟩ := (hF.image (X.d 1)).bddAbove
  have norm (x y : G) : X.d 1 (x⁻¹ * y) = X.d x y := by simpa using X.left x⁻¹ x y
  refine ⟨T, ?_⟩
  intro U V huv a b c d ha hb hc hd hac hbd
  have hk : a⁻¹ * c ∈ B := (norm a c).le.trans hac
  have hl : b⁻¹ * d ∈ B := (norm b d).le.trans hbd
  have hne : b⁻¹ * d ∉ H := fun h => huv (hb.symm.trans ((QuotientGroup.eq.mpr h).trans hd))
  have hab : a⁻¹ * b ∈ H := QuotientGroup.eq.mp (ha.trans hb.symm)
  have hcd : c⁻¹ * d ∈ H := QuotientGroup.eq.mp (hc.trans hd.symm)
  have hin : a⁻¹ * b ∈ F := by
    refine Set.mem_iUnion₂.mpr ⟨_, hk, Set.mem_iUnion₂.mpr ⟨_, hl, hne, hab, ?_⟩⟩
    rw [show (a⁻¹ * c)⁻¹ * (a⁻¹ * b) * (b⁻¹ * d) = c⁻¹ * d by group]
    exact hcd
  exact hT ⟨_, hin, norm a b⟩

/-- The diameter bound is independent of the two distinct cosets. -/
theorem bounded_overlap (hp : X.Proper)
    (hm : ∀ g : G, g ∉ H → Set.Finite {h : G | h ∈ H ∧ g⁻¹ * h * g ∈ H})
    (s : ℕ) :
    ∃ T : ℕ, ∀ (U V : G ⧸ H), U ≠ V → ∀ (x y : G),
      X.dist x U ≤ s → X.dist x V ≤ s → X.dist y U ≤ s → X.dist y V ≤ s →
      X.d x y ≤ T := by
  obtain ⟨T, hT⟩ := bounded_connectors hp hm (s+s)
  refine ⟨s + T + s, ?_⟩
  intro U V huv x y hx hx' hy hy'
  obtain ⟨a, ha, hxa⟩ := X.nearest x U
  obtain ⟨b, hb, hyb⟩ := X.nearest y U
  obtain ⟨c, hc, hxc⟩ := X.nearest x V
  obtain ⟨d, hd, hyd⟩ := X.nearest y V
  have hac : X.d a c ≤ s + s := by
    have := X.tri a x c
    rw [X.symm a x] at this
    omega
  have hbd : X.d b d ≤ s + s := by
    have := X.tri b y d
    rw [X.symm b y] at this
    omega
  have hab := hT U V huv a b c d ha hb hc hd hac hbd
  have h1 := X.tri x a b
  have h2 := X.tri x b y
  rw [X.symm b y] at h2
  omega

end K2148.Cay
