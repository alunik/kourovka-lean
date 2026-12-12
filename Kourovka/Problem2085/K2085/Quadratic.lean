import K2085.QuadraticExtract
import K2085.QuadraticSplit

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085
open FreeGroup
namespace Quadratic
variable {α : Type}

theorem add_block (bs : List (SurfaceBlock α)) (z : SurfaceBlock α) :
    (bs ++ [z]).flatMap blockWord = bs.flatMap blockWord ++ blockWord z := by
  simp

/-- Induct on the length of the remaining raw word. The old blocks use up
both occurrences of each of their arguments. -/
theorem solve (g : FreeGroup α)
    (hf : ∀ e : FreeGroup α ≃* FreeGroup α, ∀ a, 2 ≤ occ (e g).toWord a)
    (n : ℕ) :
    ∀ (bs : List (SurfaceBlock α)) (w : Word α) (e : FreeGroup α ≃* FreeGroup α),
      w.length = n → Twice (bs.flatMap blockWord) w →
      e g = mk (bs.flatMap blockWord) * mk w → Surface g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro bs w e hn ht he
    by_cases hnil : w = []
    · subst w
      refine ⟨e,bs,?_,?_⟩
      · change e g = mk (bs.flatMap blockWord) * 1 at he
        rwa [mul_one] at he
      intro a
      specialize ht a
      rw [cnt_blocks,cnt_nil] at ht
      omega
    have hcnt : ∀ a, cnt w a = 0 ∨ cnt w a = 2 := by
      intro a
      specialize ht a
      rw [cnt_blocks] at ht
      omega
    cases shape w hnil hcnt with
    | square u x v d =>
      obtain ⟨f,hf',ht'⟩ := square_extract _ u x v d ht
      have hlt : (u ++ invRev v ++ d).length < n := by
        simp only [List.length_append,List.length_singleton,invRev_length] at hn ⊢
        omega
      refine ih _ hlt (bs ++ [Sum.inl x.1]) _ (e.trans f) rfl ?_ ?_
      · rwa [add_block]
      change f (e g) = _
      rw [he,hf',add_block]
    | crossing u x y b c d hxy =>
      obtain ⟨f,hf',ht'⟩ := crossing_extract _ u x y b c d hxy ht
      have hlt : (u ++ c ++ b ++ d).length < n := by
        simp only [List.length_append,List.length_singleton] at hn ⊢
        omega
      refine ih _ hlt (bs ++ [Sum.inr (x.1,y.1)]) _ (e.trans f) rfl ?_ ?_
      · rwa [add_block]
      change f (e g) = _
      rw [he,hf',add_block]
    | cancel u x d =>
      specialize ht x.1
      simp only [cnt_app,cnt_bar,cnt_self] at ht
      have hz : cnt (bs.flatMap blockWord ++ (u ++ d)) x.1 = 0 := by
        rw [cnt_app,cnt_app]
        omega
      have he' : e g = mk (bs.flatMap blockWord ++ (u ++ d)) := by
        rw [he]
        simp only [append_mk,bar_mk]
        group
      have hc := hf e x.1
      rw [he',omitted _ _ hz] at hc
      omega
end Quadratic

open Quadratic in
theorem quadratic_surface {α : Type} [Fintype α] (w : Word α)
    (h : ∀ a, occ w a = 2)
    (hf : ∀ e : FreeGroup α ≃* FreeGroup α, ∀ a : α, 2 ≤ occ (e (FreeGroup.mk w)).toWord a) :
    Surface (FreeGroup.mk w) := by
  refine solve _ hf w.length [] w (MulEquiv.refl _) rfl ?_ rfl
  intro a
  simpa only [List.flatMap_nil,cnt_nil,zero_add,occ_cnt] using h a

end K2085
