import K1252.Test
import K1252.PathCross
import K1252.HollandOrder

set_option autoImplicit false
noncomputable section
namespace K1252
open Set
variable {κ D : Type} [LinearOrder D] {L : ℕ} {P : PointTest κ}

def Ball (κ : Type) (L : ℕ) := {w : FreeGroup κ // wlen w ≤ L}

instance [Finite κ] : Finite (Ball κ L) := by
  classical
  let A := {l : List (κ × Bool) | l.length ≤ L}
  have ha : A.Finite := List.finite_length_le _ _
  have hf := ha.image FreeGroup.mk
  change Set.Finite {w : FreeGroup κ | wlen w ≤ L}
  apply hf.subset
  intro w hw
  exact ⟨w.toWord,hw,FreeGroup.mk_toWord⟩

def signatures (L : ℕ) (P : PointTest κ) : Set (Ball κ L → Bool) :=
  {s | ∃ (D : Type) (_ : LinearOrder D) (A : κ → Perm D) (x : D),
    ¬P A x ∧ ∀ w, s w = true ↔ x < walk A x w.val}

def failures (L : ℕ) (P : PointTest κ) : Set (FreeGroup κ → Bool) :=
  (fun s (w : Ball κ L) => s w.val) ⁻¹' signatures L P

theorem failures_clopen [Finite κ] (L : ℕ) (P : PointTest κ) :
    IsClopen (failures L P) := by
  have ht : IsClopen (signatures L P) := ⟨isClosed_discrete _,isOpen_discrete _⟩
  exact ht.preimage (continuous_pi fun w => continuous_apply w.val)

theorem mem_failures_iff (hl : LocalAt L P) (A : κ → Perm D) (x : D)
    {s : FreeGroup κ → Bool}
    (hs : ∀ w, wlen w ≤ L → (s w = true ↔ x < walk A x w)) :
    s ∈ failures L P ↔ ¬P A x := by
  constructor
  · rintro ⟨E, o, Y, q, hq, he⟩
    exact fun hx => hq ((hl A x Y q (fun w hw => by
      rw [← not_lt, ← not_lt]
      exact not_congr ((hs w hw).symm.trans (he ⟨w,hw⟩)))).mp hx)
  · exact fun hx => ⟨D, inferInstance, A, x, hx, fun w => hs w.val w.property⟩

namespace Path
variable {G : Type} [Group G] {s : G → Bool}

theorem Positive.flip (h : Positive s) (g : G) (hg : g ≠ 1) (hn : s g ≠ true) :
    s g⁻¹ = true := (h.2.1 g hg).mpr (by cases he : s g <;> simp_all)

theorem Positive.cone (h : Positive s) : Holland.Cone {g | s g = true} := by
  refine ⟨by simp [h.1],fun {a b} ha hb => h.2.2 a b ha hb,?_⟩
  intro a b ha hb hab
  by_cases e : a = 1
  · subst a; rw [one_mul] at hab; exact hb hab
  exact hb (by simpa using h.2.2 _ _ (h.flip a e ha) (show s (a*b) = true from hab))

theorem Positive.total (h : Positive s) :
    ∀ g : G, s g ≠ true → s g⁻¹ ≠ true → g = 1 := by
  intro g hn hi
  by_contra ne
  exact hi (h.flip g ne hn)

@[instance_reducible] def Positive.order (h : Positive s) := Holland.rightLinear h.cone h.total

theorem Positive.right (h : Positive s) : letI := h.order; MulRightMono G := by
  letI := h.order
  constructor
  intro x a b hab
  change s (a*b⁻¹) ≠ true at hab
  change s (a*x*(b*x)⁻¹) ≠ true
  simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using hab

theorem Positive.lt (h : Positive s) (a w : G) :
    letI := h.order
    shift a s w = true ↔ a < a * w := by
  letI := h.order
  rw [← not_le]
  change s _ = true ↔ ¬ s (a*w*a⁻¹) ≠ true
  exact not_not.symm

end Path
end K1252
