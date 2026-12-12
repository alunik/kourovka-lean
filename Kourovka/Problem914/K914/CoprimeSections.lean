import K914.CoprimeAbelian

/-! Restricting and projecting actions. The main point is that the stabilizer
of a coset has a fixed representative in the coprime situation. -/

namespace K914.Coprime
open MulAction
variable {P W : Type*} [Group P] [Group W]

section Stable

variable {ρ : P →* MulAut W} {N : Subgroup W}

lemma Stable.map_eq (s : Stable ρ N) (g : P) : N.map (ρ g).toMonoidHom = N := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact s g x hx
  · intro w hw
    refine ⟨ρ g⁻¹ w, s g⁻¹ w hw, ?_⟩
    change ρ g (ρ g⁻¹ w) = w
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

noncomputable def Stable.onSub (s : Stable ρ N) : P →* MulAut N where
  toFun g := ((ρ g).subgroupMap N).trans (MulEquiv.subgroupCongr (s.map_eq g))
  map_one' := by
    apply MulEquiv.ext
    intro w
    apply Subtype.ext
    change ρ 1 (w : W) = w
    rw [map_one, MulAut.one_apply]
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    intro w
    apply Subtype.ext
    change ρ (g*h) (w : W) = ρ g (ρ h w)
    rw [map_mul, MulAut.mul_apply]

lemma Stable.onSub_apply (s : Stable ρ N) (g : P) (w : N) :
    (s.onSub g w : W) = ρ g (w : W) := rfl

lemma Split.onSub {X Y : Subgroup P} (hs : Split X Y ρ) (s : Stable ρ N) :
    Split X Y s.onSub := by
  intro x hx y hy w hw
  have hfix : ρ (x*y) (w : W) = w := congrArg Subtype.val hw
  have h := hs x hx y hy w hfix
  exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩

variable [N.Normal]

noncomputable def Stable.onQuot (s : Stable ρ N) : P →* MulAut (W ⧸ N) where
  toFun g := QuotientGroup.congr N N (ρ g) (s.map_eq g)
  map_one' := by
    apply MulEquiv.ext
    intro w
    refine QuotientGroup.induction_on w ?_
    intro v
    change (ρ 1 v : W ⧸ N) = (v : W ⧸ N)
    rw [map_one, MulAut.one_apply]
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    intro w
    refine QuotientGroup.induction_on w ?_
    intro v
    change (ρ (g*h) v : W ⧸ N) = (ρ g (ρ h v) : W ⧸ N)
    rw [map_mul, MulAut.mul_apply]

lemma Stable.onQuot_mk (s : Stable ρ N) (g : P) (w : W) :
    s.onQuot g (w : W ⧸ N) = (ρ g w : W ⧸ N) := rfl

end Stable


section Coprime

variable {p : ℕ} [Fact p.Prime] {ρ : P →* MulAut W} {N : Subgroup W} [N.Normal]

lemma Stable.fixed_lift [Finite W] (s : Stable ρ N) (hP : IsPGroup p P)
    (hW : ¬ p ∣ Nat.card W) (t : W ⧸ N) :
    ∃ w : W, (w : W ⧸ N) = t ∧ ∀ g : P, s.onQuot g t = t → ρ g w = w := by
  let : MulAction P (W ⧸ N) := MulAction.compHom _ s.onQuot
  let T : Subgroup P := stabilizer P t
  let F := {w : W // (w : W ⧸ N) = t}
  have move (g : T) (w : F) : (ρ g.val w.val : W ⧸ N) = t := by
    rw [← s.onQuot_mk, w.property]
    exact g.property
  let : MulAction T F := {
    smul := fun g w => ⟨ρ g.val w.val, move g w⟩
    one_smul := by
      intro w
      apply Subtype.ext
      change ρ 1 w.val = w.val
      rw [map_one, MulAut.one_apply]
    mul_smul := by
      intro g h w
      apply Subtype.ext
      change ρ (g.val*h.val) w.val = ρ g.val (ρ h.val w.val)
      rw [map_mul, MulAut.mul_apply] }
  have hcard : Nat.card F = Nat.card N := by
    have h := QuotientGroup.card_preimage_mk N ({t} : Set (W ⧸ N))
    have hc : Nat.card ({t} : Set (W ⧸ N)) = 1 := by simp
    rw [hc, mul_one] at h
    exact h
  have hcop : ¬ p ∣ Nat.card F := by
    rw [hcard]
    exact fun d => hW (dvd_trans d N.card_subgroup_dvd_card)
  obtain ⟨w, hw⟩ := (hP.to_subgroup T).nonempty_fixed_point_of_prime_not_dvd_card F hcop
  refine ⟨w.val, w.property, ?_⟩
  intro g hg
  exact congrArg Subtype.val (mem_fixedPoints.mp hw (⟨g, hg⟩ : T))

lemma Split.onQuot [Finite W] {X Y : Subgroup P} (hs : Split X Y ρ) (s : Stable ρ N)
    (hP : IsPGroup p P) (hW : ¬ p ∣ Nat.card W) : Split X Y s.onQuot := by
  intro x hx y hy t ht
  obtain ⟨w, hw, hfix⟩ := s.fixed_lift hP hW t
  obtain ⟨h₁, h₂⟩ := hs x hx y hy w (hfix _ ht)
  rw [← hw, s.onQuot_mk, s.onQuot_mk, h₁, h₂]
  exact ⟨rfl, rfl⟩

lemma Stable.trivial_of_sub_quot [Finite W] (s : Stable ρ N) (hP : IsPGroup p P)
    (hW : ¬ p ∣ Nat.card W) (g : P) (hsub : s.onSub g = 1) (hq : s.onQuot g = 1) :
    ρ g = 1 := by
  apply MulEquiv.ext
  intro v
  obtain ⟨w, hw, hfix⟩ := s.fixed_lift hP hW (v : W ⧸ N)
  have hg := hfix g (by rw [hq, MulAut.one_apply])
  have hm : w⁻¹ * v ∈ N := QuotientGroup.eq.mp hw
  have hk : ρ g (w⁻¹ * v) = w⁻¹ * v := by
    have h := DFunLike.congr_fun hsub (⟨_, hm⟩ : N)
    exact congrArg Subtype.val h
  rw [map_mul, map_inv, hg] at hk
  exact mul_left_cancel hk

lemma Stable.commute_of_sub_quot [Finite W] (s : Stable ρ N) (hP : IsPGroup p P)
    (hW : ¬ p ∣ Nat.card W) (g h : P)
    (hsub : Commute (s.onSub g) (s.onSub h))
    (hq : Commute (s.onQuot g) (s.onQuot h)) :
    Commute (ρ g) (ρ h) := by
  have he := s.trivial_of_sub_quot hP hW ((g*h) * (h*g)⁻¹)
    (by rw [map_mul, map_inv, map_mul, map_mul, hsub.eq, mul_inv_cancel])
    (by rw [map_mul, map_inv, map_mul, map_mul, hq.eq, mul_inv_cancel])
  rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one] at he
  exact he

end Coprime
end K914.Coprime
