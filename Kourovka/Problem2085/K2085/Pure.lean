import K2085.PureTriple

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085
open FreeGroup hiding map_mul map_inv map_one
variable {α : Type}

/-- In a free basis, a product of squares or a product of commutators,
using every generator exactly once as a block argument. -/
def PureSurface (g : FreeGroup α) : Prop :=
  ∃ (e : FreeGroup α ≃* FreeGroup α) (bs : List (SurfaceBlock α)),
    e g = mk (bs.flatMap blockWord) ∧
    (∀ a, (bs.flatMap blockNames).countP (fun x => decide (x = a)) = 1) ∧
    ((∀ b ∈ bs, ∃ x, b = Sum.inl x) ∨ (∀ b ∈ bs, ∃ x y, b = Sum.inr (x,y)))

namespace Pure
open Quadratic

def value (bs : List (SurfaceBlock α)) := mk (bs.flatMap blockWord)
def once (bs : List (SurfaceBlock α)) : Prop :=
  ∀ a, (bs.flatMap blockNames).countP (fun x => decide (x = a)) = 1

def squares (bs : List (SurfaceBlock α)) : Prop :=
  ∀ b ∈ bs, ∃ x, b = Sum.inl x

theorem squares_add {p : List (SurfaceBlock α)} (hp : squares p) (a : α) :
    squares (p ++ [Sum.inl a]) := by
  intro b hb
  rcases List.mem_append.mp hb with h|h
  · exact hp b h
  exact ⟨a,List.mem_singleton.mp h⟩

theorem value_app (p s : List (SurfaceBlock α)) : value (p ++ s) = value p * value s := by
  rw [value,List.flatMap_append,append_mk]; rfl

theorem value_cons (b : SurfaceBlock α) (s : List (SurfaceBlock α)) :
    value (b :: s) = mk (blockWord b) * value s := by
  rw [value,List.flatMap_cons,append_mk]; rfl

theorem rotate {p s : List (SurfaceBlock α)} (h : once (p ++ s)) : once (s ++ p) := by
  intro a
  specialize h a
  rw [List.flatMap_append,List.countP_append] at h ⊢
  exact (Nat.add_comm _ _).trans h

theorem replace (p s : List (SurfaceBlock α)) (a b c : α)
    (h : once (p ++ Sum.inl a :: Sum.inr (b,c) :: s)) :
    ∃ f : FreeGroup α ≃* FreeGroup α,
      f (value (p ++ Sum.inl a :: Sum.inr (b,c) :: s)) =
        value (p ++ Sum.inl a :: Sum.inl b :: Sum.inl c :: s) ∧
      once (p ++ Sum.inl a :: Sum.inl b :: Sum.inl c :: s) := by
  have hn : (p ++ Sum.inl a :: Sum.inr (b,c) :: s).flatMap blockNames =
      p.flatMap blockNames ++ a :: b :: c :: s.flatMap blockNames := by
    rw [List.flatMap_append]; rfl
  have ha := h a
  have hb := h b
  have hc := h c
  simp only [hn,List.countP_append,List.countP_cons,decide_eq_true_eq,↓reduceIte] at ha hb hc
  have hab : a ≠ b := by
    intro he
    rw [ite_eq_left he] at hb
    omega
  have hac : a ≠ c := by
    intro he
    rw [ite_eq_left he] at hc
    omega
  have hbc : b ≠ c := by
    intro he
    rw [ite_eq_left he] at hc
    omega
  obtain ⟨f,hf,hfix⟩ := three_squares a b c hab hac hbc
  have hp : f (value p) = value p := by
    apply hfix <;> rw [cnt_blocks] <;> omega
  have hs : f (value s) = value s := by
    apply hfix <;> rw [cnt_blocks] <;> omega
  refine ⟨f,?_,?_⟩
  · rw [value_app,value_app,value_cons,value_cons,value_cons,value_cons,value_cons]
    rw [map_mul,hp,← mul_assoc (mk (blockWord (Sum.inl a))) (mk (blockWord (Sum.inr (b,c)))),map_mul,hf,hs]
    simp only [mul_assoc]
  intro k
  specialize h k
  rw [hn] at h
  rw [List.flatMap_append]
  exact h

/-- Keep one square in front of the suffix. If the next block is a
commutator, replace it together with the current square by three squares.
Two of them join the processed prefix and the third becomes current. -/
theorem scan (g : FreeGroup α) (s : List (SurfaceBlock α)) :
    ∀ (p : List (SurfaceBlock α)) (a : α) (e : FreeGroup α ≃* FreeGroup α), squares p →
      e g = value (p ++ Sum.inl a :: s) → once (p ++ Sum.inl a :: s) → PureSurface g := by
  induction s with
  | nil =>
    intro p a e hp he h
    exact ⟨e,p ++ [Sum.inl a],he,h,Or.inl (squares_add hp a)⟩
  | cons w s ih =>
    intro p a e hp he h
    rcases w with b|⟨b,c⟩
    · refine ih (p ++ [Sum.inl a]) b e (squares_add hp a) ?_ ?_
      · rw [List.append_assoc]; exact he
      · rw [List.append_assoc]; exact h
    obtain ⟨f,hf,h'⟩ := replace p s a b c h
    refine ih ((p ++ [Sum.inl a]) ++ [Sum.inl b]) c (e.trans f)
      (squares_add (squares_add hp a) b) ?_ ?_
    · change f (e g) = _
      rw [he,hf,List.append_assoc,List.append_assoc]
      rfl
    · rw [List.append_assoc,List.append_assoc]
      exact h'

end Pure

open _root_.K2085.Pure in
theorem purify (g : FreeGroup α) (h : Surface g) : PureSurface g := by
  obtain ⟨e,bs,he,hb⟩ := h
  change e g = value bs at he
  by_cases hs : ∃ a, Sum.inl a ∈ bs
  · obtain ⟨a,ha⟩ := hs
    obtain ⟨p,s,hbs⟩ := List.mem_iff_append.mp ha
    subst bs
    let f := e.trans (MulAut.conj (value p)⁻¹)
    refine scan g (s ++ p) [] a f (by simp [squares]) ?_ ?_
    · change MulAut.conj (value p)⁻¹ (e g) = value ((Sum.inl a :: s) ++ p)
      rw [MulAut.conj_apply,he,value_app,value_app]
      group
    · exact rotate (p := p) (s := Sum.inl a :: s) hb
  refine ⟨e,bs,he,hb,Or.inr ?_⟩
  rintro (a|⟨a,b⟩) hmem
  · exact (hs ⟨a,hmem⟩).elim
  exact ⟨a,b,rfl⟩

end K2085
