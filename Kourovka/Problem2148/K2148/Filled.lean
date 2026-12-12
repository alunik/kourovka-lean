import K2148.FromMetric
import K2148.TriangleLift
import K2148.LiftFan
import K2148.Isolation
import K2148.ShortcutMetric

/-! Closure of the class of groups with proper thin Cayley metrics under
the power fillings used here, using the same polygon estimate. -/

namespace K2148
open Classical
noncomputable section

variable {G Q : Type} [Group G] [Group Q] {P : Subgroup G} [P.Normal]

def Hyper (G : Type) [Group G] : Prop := ∃ (X : Cay G) (D : ℕ), X.Proper ∧ X.Thin D

def Good (P : Subgroup Ground) : Prop := ∃ _ : P.Normal, Hyper (Ground ⧸ P)

theorem project_adjoin (P : Subgroup G) [P.Normal] (u : G) :
    ∃ p : (G ⧸ P) →* (G ⧸ adjoin P u), Function.Surjective p ∧
      p (QuotientGroup.mk' P u) = 1 ∧
      ∀ v, p v = 1 → v ∈ Subgroup.normalClosure ({QuotientGroup.mk' P u} : Set (G ⧸ P)) := by
  let p := QuotientGroup.lift P (QuotientGroup.mk' (adjoin P u))
    (show P ≤ (QuotientGroup.mk' (adjoin P u)).ker from
      fun _ h => (QuotientGroup.eq_one_iff _).mpr (le_adjoin _ _ h))
  have pm (x : G) : p (QuotientGroup.mk' P x) = QuotientGroup.mk' (adjoin P u) x := rfl
  refine ⟨p,?_,(pm u).trans ((QuotientGroup.eq_one_iff _).mpr (mem_adjoin P u)),?_⟩
  · intro v
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (adjoin P u) v
    exact ⟨_,pm x⟩
  · intro v hv
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective P v
    rw [pm] at hv
    have hx := (QuotientGroup.eq_one_iff _).mp hv
    have hmem := Subgroup.mem_map_of_mem (QuotientGroup.mk' P) hx
    have hh : P.map (QuotientGroup.mk' P) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨y,hy,rfl⟩
      exact (QuotientGroup.eq_one_iff _).mpr hy
    unfold adjoin at hmem
    rw [Subgroup.map_sup,hh,bot_sup_eq,Subgroup.map_normalClosure _ _
      (QuotientGroup.mk'_surjective P), Set.image_singleton] at hmem
    exact hmem

namespace Cay
variable {X Y : Cay G} {H : Subgroup G} {D K n : ℕ} {h : G} {B : ℝ}

theorem Forced.filled (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) (hp : X.Proper)
    (ht : Y.Thin D) (M : Marking G (G ⧸ H) B) (hB : 0 ≤ B)
    (hspec : ∀ a b, (M.marks a b).map Prod.fst = hf.seps hs a b)
    (hmarks : PowerMarks M h) (hd : Direction H h) (hn : 6*B < (n:ℝ))
    (p : G →* Q) (sur : Function.Surjective p) (hk : p (h^n) = 1)
    (hker : ∀ v, p v = 1 → v ∈ Subgroup.normalClosure ({h^n} : Set G))
    (hfin : Set.Finite (p '' (H : Set G))) : Hyper Q := by
  let u := h^n
  have hc : ∀ x, MonoidHom.id G x ∈ H → Commute u x :=
    fun x hx => (hd.2 x hx).1.pow_left n
  have sur' : Function.Surjective (MonoidHom.id G) := fun x => ⟨x,rfl⟩
  let f := cosetLift _ sur' H u
  have he : Correction.Equivariant (MonoidHom.id G) f := cosetLift_equivariant sur' hc
  have hu : f (QuotientGroup.mk 1) = u := cosetLift_one sur' hc
  have hn' : (n : ℤ) ≠ 0 := by
    have : (0:ℝ) < n := by linarith
    exact_mod_cast ne_of_gt this
  have hw (a : G) (j : ℤ) (hj : j ≠ 0) : M.marks a (a*u^j) =
      [(a • QuotientGroup.mk 1, (n:ℝ) * (j:ℝ))] := by
    unfold u
    rw [← zpow_natCast,← zpow_mul,hmarks _ _ (mul_ne_zero hn' hj),
      MulAction.Quotient.smul_mk,smul_eq_mul,mul_one,Int.cast_mul,Int.cast_natCast]
  have hclose : Closes M f p := by
    intro A A' A'' hx hy hz x h₁ y h₂ z h₃ h
    exact M.lift_triangle _ _ he hu hw hB hn hx hy hz h₁ h₂ h₃ (hker _ h)
  obtain ⟨Z,hZ⟩ := Y.push_exists p sur
  exact ⟨Z,D,hZ.proper hp hs hfin,hZ.thin ht sur hclose
    (hZ.permitted hf hs hspec he hu (H.pow_mem hd.1 n) hk)⟩

end Cay
end
end K2148
