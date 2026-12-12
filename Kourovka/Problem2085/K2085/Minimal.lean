import K2085.Orbit
import Mathlib.Tactic.Group
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085
open FreeGroup hiding map_inv map_one map_mul
variable {α : Type}

def Short (w : Word α) := ∀ e : FreeGroup α ≃* FreeGroup α, w.length ≤ norm (e (mk w))

theorem short_exists (g : FreeGroup α) :
    ∃ (w : Word α) (e : FreeGroup α ≃* FreeGroup α), w = (e g).toWord ∧
      IsCyclicallyReduced w ∧ Short w := by
  let P := fun n => ∃ e : FreeGroup α ≃* FreeGroup α, norm (e g) = n
  have hp : ∃ n, P n := ⟨_,MulEquiv.refl _,rfl⟩
  obtain ⟨e,he⟩ := Nat.find_spec hp
  let w := (e g).toWord
  have hw : mk w = e g := mk_toWord
  have hs : Short w := by
    intro f
    rw [hw]
    change norm (e g) ≤ _
    rw [he]
    exact Nat.find_min' hp ⟨e.trans f,rfl⟩
  refine ⟨w,e,rfl,?_,hs⟩
  let u := reduceCyclically.conjugator w
  let v := reduceCyclically w
  have h : u ++ v ++ invRev u = w :=
    reduceCyclically.conj_conjugator_reduceCyclically w
  have heq : MulAut.conj (mk u)⁻¹ (mk w) = mk v := by
    have h' : mk u * mk v * (mk u)⁻¹ = mk w := congrArg mk h
    rw [MulAut.conj_apply, ← h']
    group
  have hle := hs (MulAut.conj (mk u)⁻¹)
  rw [heq] at hle
  have hlen := congrArg List.length h
  simp only [List.length_append, invRev_length] at hlen
  have hn : norm (mk v) ≤ v.length := norm_mk_le
  have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hu] at h
  have hv : v = w := by simpa [invRev] using h
  rw [← hv]
  exact reduceCyclically.isCyclicallyReduced isReduced_toWord

namespace Whitehead
def unitLetter (v : Letter α) := mk [v]
def gap (v : Letter α) (c : Letter α → Bool) (x : Letter α) : FreeGroup α :=
  if c x = c v then unitLetter v else 1

def splice (v : Letter α) (c : Letter α → Bool) (a : α) :=
  if a = v.1 then FreeGroup.of a else gap v c (a,true) * FreeGroup.of a * (gap v c (a,false))⁻¹

def undo (v : Letter α) (c : Letter α → Bool) (a : α) :=
  if a = v.1 then FreeGroup.of a else (gap v c (a,true))⁻¹ * FreeGroup.of a * gap v c (a,false)

theorem fixes {v : Letter α} (c : Letter α → Bool) (f : α → FreeGroup α)
    (hf : f v.1 = FreeGroup.of v.1) (x : Letter α) : lift f (gap v c x) = gap v c x := by
  unfold gap
  split
  · rcases v with ⟨a,_|_⟩
    · change lift f (FreeGroup.of a)⁻¹ = _
      rw [map_inv, lift_apply_of, hf]; rfl
    · exact (lift_apply_of (f := f)).trans hf
  · exact map_one _

theorem cancel (f g : α → FreeGroup α)
    (h : ∀ a, lift f (g a) = FreeGroup.of a) : Function.LeftInverse (lift f) (lift g) := by
  intro x
  have hh : ∀ a, ((lift f).comp (lift g)) (FreeGroup.of a) = FreeGroup.of a := by simp [h]
  exact (lift_unique ((lift f).comp (lift g)) hh).trans (lift_of_apply x)

def changeBasis (v : Letter α) (c : Letter α → Bool) : FreeGroup α ≃* FreeGroup α where
  toFun := lift (splice v c)
  invFun := lift (undo v c)
  left_inv := by
    apply cancel
    intro a
    have h : undo v c v.1 = FreeGroup.of v.1 := by simp [undo]
    by_cases he : a = v.1
    · simp [splice, he, h]
    · rw [splice,ite_eq_right he,map_mul,map_mul,map_inv,lift_apply_of,
        fixes c _ h, fixes c _ h,undo,ite_eq_right he]
      group
  right_inv := by
    apply cancel
    intro a
    have h : splice v c v.1 = FreeGroup.of v.1 := by simp [splice]
    by_cases he : a = v.1
    · simp [undo, he, h]
    · rw [undo,ite_eq_right he,map_mul,map_mul,map_inv,lift_apply_of,
        fixes c _ h, fixes c _ h,splice,ite_eq_right he]
      group
  map_mul' := map_mul _

theorem splice_letter (v : Letter α) (c : Letter α → Bool)
    (hc : c v ≠ c (bar v)) (x : Letter α) :
    changeBasis v c (mk [x]) =
      gap v c x * (if x.1 = v.1 then 1 else mk [x]) * (gap v c (bar x))⁻¹ := by
  have fixed : changeBasis v c (mk [v]) = mk [v] := by
    have h : splice v c v.1 = FreeGroup.of v.1 := by simp [splice]
    rcases v with ⟨a,_|_⟩
    · change lift (splice (a,false) c) (FreeGroup.of a)⁻¹ = (FreeGroup.of a)⁻¹
      rw [map_inv,lift_apply_of,h]
    · exact (lift_apply_of (f := splice (a,true) c)).trans h
  by_cases he : x.1 = v.1
  · rw [ite_eq_left he]
    have hor : x = v ∨ x = bar v := by
      rcases x with ⟨x,_|_⟩ <;> rcases v with ⟨y,_|_⟩ <;> simp [bar] at he ⊢ <;> exact he
    rcases hor with rfl|rfl
    · simp [fixed,gap,hc.symm,unitLetter]
    · rw [show mk [bar v] = (mk [v])⁻¹ from rfl,map_inv,fixed,bar_bar]
      simp [gap,hc.symm,unitLetter]
  · rw [ite_eq_right he]
    rcases x with ⟨a,_|_⟩
    · change lift (splice v c) (FreeGroup.of a)⁻¹ =
        gap v c (a,false) * (FreeGroup.of a)⁻¹ * (gap v c (a,true))⁻¹
      rw [map_inv,lift_apply_of,splice,ite_eq_right he]
      group
    · change lift (splice v c) (FreeGroup.of a) = _
      rw [lift_apply_of, splice, ite_eq_right he]
      rfl

theorem cost (v : Letter α) (c : Letter α → Bool) (hc : c v ≠ c (bar v))
    (x y : Letter α) :
    norm ((gap v c y)⁻¹ * changeBasis v c (mk [x]) * gap v c (bar x)) +
      (if x.1 = v.1 then 1 else 0) ≤ 1 + (if c y ≠ c x then 1 else 0) := by
  let u : FreeGroup α := if x.1 = v.1 then 1 else mk [x]
  have he : (gap v c y)⁻¹ * changeBasis v c (mk [x]) * gap v c (bar x)
      = (gap v c y)⁻¹ * gap v c x * u := by
    rw [splice_letter v c hc]
    dsimp only [u]
    group
  rw [he]
  have hu : norm u + (if x.1 = v.1 then 1 else 0) ≤ 1 := by
    dsimp [u]
    split
    · simp [norm_one]
    · simpa using (norm_mk_le (L₁ := [x]))
  have hv : norm (unitLetter v) ≤ 1 := norm_mk_le
  have hg : norm ((gap v c y)⁻¹ * gap v c x) ≤ (if c y ≠ c x then 1 else 0) := by
    by_cases h : c y = c x
    · have hx : gap v c y = gap v c x := by simp only [gap,h]
      rw [hx, inv_mul_cancel, norm_one]; exact Nat.zero_le _
    · dsimp only [gap]
      split_ifs <;> simp_all only [inv_mul_cancel, inv_one, one_mul, mul_one, norm_one,
        norm_inv_eq] <;> omega
  have ht := norm_mul_le ((gap v c y)⁻¹ * gap v c x) u
  omega

open Finset in
theorem count_set {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] :
    (∑ i, if p i then 1 else 0 : ℕ) = Set.ncard {i | p i} := by
  have he : {i | p i}.toFinset = univ.filter p := by ext; simp
  rw [Set.ncard_eq_toFinset_card',he,← Finset.sum_filter]
  simp

open Finset in
theorem cut_count (w : Word α) (i₀ : Phase w)
    (f : Phase w → ℕ) (a b : Phase w → Prop) [DecidablePred a] [DecidablePred b]
    (h : ∀ i, (f (nxt w i) + (if nxt w i = i₀ then w.length else 0)) +
      (if a i then 1 else 0) ≤ f i + (1 + if b i then 1 else 0)) :
    Set.ncard {i | a i} ≤ Set.ncard {i | b i} := by
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, Equiv.sum_comp (nxt w) (fun i => f i + if i = i₀ then w.length else 0),
    sum_add_distrib, sum_add_distrib (f := f) (g := fun i => 1 + if b i then 1 else 0),
    sum_add_distrib (f := fun _ => 1) (g := fun i => if b i then 1 else 0),
    count_set a, count_set b] at ht
  simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, Phase,
    Fintype.card_fin, smul_eq_mul, mul_one] at ht
  rw [← Nat.add_assoc] at ht
  exact Nat.le_of_add_le_add_left ht

theorem cuts (w : Word α) (hne : w ≠ []) (hs : Short w) : MinimalCuts w := by
  intro v c hc
  let o : Phase w := ⟨0,List.length_pos_iff.mpr hne⟩
  let g := fun i => gap v c (lhs w i)
  let e := changeBasis v c
  let t := fun i => (g o)⁻¹ * e (pre w i) * g i
  let d := fun i => (g i)⁻¹ * e (mk [rhs w i]) * g (nxt w i)
  have ho : pre w o = 1 := rfl
  have hto : t o = 1 := by simp [t,ho]
  refine cut_count w o (fun i => norm (t i)) (fun i => (rhs w i).1 = v.1)
    (fun i => c (lhs w i) ≠ c (rhs w i)) ?_
  intro i
  have hcost : norm (d i) + (if (rhs w i).1 = v.1 then 1 else 0)
      ≤ 1 + if c (lhs w i) ≠ c (rhs w i) then 1 else 0 := by
    have hl : lhs w (nxt w i) = bar (rhs w i) := by simp [lhs, rhs]
    dsimp only [d,g]
    rw [hl]
    exact cost v c hc _ _
  have hcom : t i * d i = (g o)⁻¹ * e (pre w i * mk [rhs w i]) * g (nxt w i) := by
    dsimp only [t, d]
    rw [map_mul]
    group
  have hle : norm (t (nxt w i)) + (if nxt w i = o then w.length else 0) ≤
      norm (t i * d i) := by
    rw [hcom, pre_step]
    by_cases hi : nxt w i = o
    · rw [ite_eq_left hi,hi,hto,norm_one,zero_add,ho, mul_one, ite_eq_left (show o.val = 0 from rfl)]
      have he := hs (e.trans (MulAut.conj (g o)⁻¹))
      rw [MulEquiv.trans_apply,MulAut.conj_apply,inv_inv] at he
      exact he
    · have hne' : (nxt w i).val ≠ 0 := fun h => hi (Fin.ext h)
      rw [ite_eq_right hi,add_zero,ite_eq_right hne',one_mul]
  have htr := norm_mul_le (t i) (d i)
  omega

end Whitehead
end K2085
