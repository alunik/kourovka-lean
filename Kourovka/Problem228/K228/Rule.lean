import K228.Level
import K228.Eval
import K228.First
noncomputable section
namespace K228
open Classical
universe u
def mark {X : Type*} [LinearOrder X] (a b : X) : ℤ :=
  if b = a then 0 else if a < b then 1 else -1

section
variable {X : Type*} [LinearOrder X] {a b : X}
@[simp] theorem mark_same (a : X) : mark a a = 0 := ite_eq_left rfl
@[simp] theorem mark_eq : mark a b = 0 ↔ b = a := by
  unfold mark; split_ifs <;> simp_all
@[simp] theorem mark_pos : 0 < mark a b ↔ a < b := by
  unfold mark; split_ifs <;> simp_all
@[simp] theorem mark_nonneg : 0 ≤ mark a b ↔ a ≤ b := by
  unfold mark; split_ifs <;> simp_all [le_iff_eq_or_lt,eq_comm]
theorem mark_swap (a b : X) : mark a b = -mark b a := by
  rcases lt_trichotomy a b with h|h|h
  · simp [mark,h,h.ne,h.ne',h.not_gt]
  · simp [h]
  · simp [mark,h,h.ne,h.ne',h.not_gt]
theorem mark_mono {Y : Type*} [LinearOrder Y] (f : X → Y) (hf : StrictMono f) (a b : X) :
    mark (f a) (f b) = mark a b := by
  simp [mark,hf.injective.eq_iff,hf.lt_iff_lt]
end

namespace Word
variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] {C : Sys G}

structure Rule (s : Word C → ℤ) : Prop where
  hout : ∀ w, Out w → s w = mark 1 w.g
  hnorm : ∀ k w, s (norm k w) = s w
  htest : ∀ (d : Cut G) (w : Word C), Under d w → w.g ∈ d.val →
    s w = if (eval d w).b = 0 then first (fun z => s ((eval d w).f z)) else mark 0 (eval d w).b

variable {s : Word C → ℤ}
theorem Rule.tail_eq (r : Rule s) (g : G) : s (tail g) = mark 1 g :=
  r.hout _ (by simp [Out])
theorem Rule.one (r : Rule s) : s 1 = 0 := by simpa using r.tail_eq 1
theorem Rule.wf (r : Rule s) (d : Cut G) (w : Word C) :
    Set.IsWF {z | s ((eval d w).f z) ≠ 0} := by
  apply (eval_wf d w).mono
  intro z hz he
  exact hz ((congrArg s he).trans r.one)

theorem mark_norm (k : G) (w : Word C) : mark 1 (norm k w).g = mark 1 w.g := by
  have h : StrictMono (fun x : G => k * x * k⁻¹) :=
    fun _ _ h => mul_lt_mul_left (mul_lt_mul_right h _) _
  simpa using mark_mono _ h 1 w.g
end Word
end K228
