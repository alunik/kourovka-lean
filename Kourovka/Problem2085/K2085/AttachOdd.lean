import K2085.AttachRoom
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Attach

variable {α Q J U I Z : Type} {w : Word α} {N : ℕ} [Fintype J]

def disj (p : α → Equiv.Perm U) (r : α → Equiv.Perm Q) (x : α) : Equiv.Perm (U ⊕ Q) :=
  Equiv.sumCongr (p x) (r x)

def left (Q : Type) (s : U × Z) : (U ⊕ Q) × Z := (Sum.inl s.1, s.2)
def right (U : Type) (s : Q × Z) : (U ⊕ Q) × Z := (Sum.inr s.1, s.2)

theorem disj_left (p : α → Equiv.Perm U) (r : α → Equiv.Perm Q)
    (s : U × Phase w) :
    adv w (disj p r) (left Q s) = left Q (adv w p s) := by
  change (step (disj p r) (rhs w s.2) (Sum.inl s.1), nxt w s.2) =
    (Sum.inl (step p (rhs w s.2) s.1), nxt w s.2)
  unfold step
  split <;> rfl

theorem disj_right (p : α → Equiv.Perm U) (r : α → Equiv.Perm Q)
    (s : Q × Phase w) :
    adv w (disj p r) (right U s) = right U (adv w r s) := by
  change (step (disj p r) (rhs w s.2) (Sum.inr s.1), nxt w s.2) =
    (Sum.inr (step r (rhs w s.2) s.1), nxt w s.2)
  unfold step
  split <;> rfl

theorem disj_left_pow (p : α → Equiv.Perm U) (r : α → Equiv.Perm Q)
    (s : U × Phase w) (n : ℕ) :
    (adv w (disj p r) ^ n) (left Q s) = left Q ((adv w p ^ n) s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, disj_left, pow_succ', Equiv.Perm.mul_apply]

theorem disj_right_pow (p : α → Equiv.Perm U) (r : α → Equiv.Perm Q)
    (s : Q × Phase w) (n : ℕ) :
    (adv w (disj p r) ^ n) (right U s) = right U ((adv w r ^ n) s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, disj_right, pow_succ', Equiv.Perm.mul_apply]

theorem state_left (p : α → Equiv.Perm U) (r : α → Equiv.Perm Q)
    (u : U) (i : Phase w) :
    StateAt w (disj p r) (Sum.inl u) i = left Q (StateAt w p u i) := by
  unfold StateAt
  split <;> rfl

theorem state_right (p : α → Equiv.Perm U) (r : α → Equiv.Perm Q)
    (u : Q) (i : Phase w) :
    StateAt w (disj p r) (Sum.inr u) i = right U (StateAt w r u i) := by
  unfold StateAt
  split <;> rfl

namespace Pieces
variable {R : AttachRegular w N Q J} {q : Q} (Y : Pieces R q U I)

def liveSum (s : (U ⊕ Q) × Phase w) : Prop :=
  Sum.elim (fun u => Y.live (u,s.2)) (fun _ => True) s.1

def trSum (s : (U ⊕ Q) × Phase w) : Option (I ⊕ J) :=
  Sum.elim (fun u => (Y.tr (u,s.2)).map Sum.inl) (fun r => some (Sum.inr (R.tr (r,s.2)))) s.1

theorem tr_left (s : U × Phase w) :
    Y.trSum (left Q s) = (Y.tr s).map Sum.inl := rfl

theorem tr_right (s : Q × Phase w) :
    Y.trSum (right U s) = some (Sum.inr (R.tr s)) := rfl

theorem sum_orbit (s t : (U ⊕ Q) × Phase w) (hs : Y.liveSum s) :
    Y.trSum s = Y.trSum t ↔ ∃ n : ℕ, (adv w (disj Y.p R.p) ^ n) s = t := by
  rcases s with ⟨u|u,i⟩ <;> rcases t with ⟨v|v,j⟩
  · change Y.trSum (left Q (u,i)) = Y.trSum (left Q (v,j)) ↔
      ∃ n : ℕ, (adv w (disj Y.p R.p) ^ n) (left Q (u,i)) = left Q (v,j)
    rw [tr_left, tr_left]
    have he : Function.Injective (fun a : Option I => a.map (Sum.inl : I → I ⊕ J)) := by
      rintro (_|a) (_|b) <;> simp
    have hl : Function.Injective (left (U := U) (Z := Phase w) Q) := by
      rintro ⟨a,x⟩ ⟨b,y⟩; simp [left]
    simp only [he.eq_iff, Y.orbit (u,i) (v,j) hs, disj_left_pow, hl.eq_iff]
  · change Y.trSum (left Q (u,i)) = Y.trSum (right U (v,j)) ↔
      ∃ n : ℕ, (adv w (disj Y.p R.p) ^ n) (left Q (u,i)) = right U (v,j)
    rw [tr_left, tr_right]
    simp only [disj_left_pow]
    cases Y.tr (u,i) <;> simp [left,right]
  · change Y.trSum (right U (u,i)) = Y.trSum (left Q (v,j)) ↔
      ∃ n : ℕ, (adv w (disj Y.p R.p) ^ n) (right U (u,i)) = left Q (v,j)
    rw [tr_right, tr_left]
    simp only [disj_right_pow]
    cases Y.tr (v,j) <;> simp [left,right]
  · change Y.trSum (right U (u,i)) = Y.trSum (right U (v,j)) ↔
      ∃ n : ℕ, (adv w (disj Y.p R.p) ^ n) (right U (u,i)) = right U (v,j)
    have hr : Function.Injective (right (Q := Q) (Z := Phase w) U) := by
      rintro ⟨a,x⟩ ⟨b,y⟩; simp [right]
    simp only [tr_right, Option.some.injEq, Sum.inr.injEq, R.orbit, disj_right_pow, hr.eq_iff]

/-- An additional, untouched regular cover changes the parity. -/
def extra (hg : Good w (fun _ => True)) : Pieces R q (U ⊕ Q) (I ⊕ J) where
  p := disj Y.p R.p
  live := Y.liveSum
  stable := by
    rintro ⟨u|r,i⟩
    · change Y.liveSum (adv _ _ (left Q (u,i))) ↔ Y.live (u,i)
      rw [disj_left]
      exact Y.stable _
    · change Y.liveSum (adv _ _ (right U (r,i))) ↔ True
      rw [disj_right]
      exact Iff.rfl
  good := by
    rintro (u|r)
    · exact Y.good u
    · exact hg
  outside := by
    rintro (u|r)
    · exact Y.outside u
    · obtain ⟨_,i,_⟩ := Y.missed
      exact ⟨i,trivial⟩
  missed := by
    obtain ⟨u,i,h⟩ := Y.missed
    exact ⟨Sum.inl u,i,h⟩
  tr := Y.trSum
  ordinary := by
    rintro ⟨u|r,i⟩
    · change Y.live (u,i) ↔ Y.trSum (left Q (u,i)) ≠ none
      rw [Y.ordinary, tr_left]
      cases Y.tr (u,i) <;> simp
    · exact iff_of_true trivial (Option.some_ne_none _)
  onto := by
    rintro (a|b)
    · obtain ⟨s,hs⟩ := Y.onto a
      exact ⟨left Q s, by rw [tr_left,hs]; rfl⟩
    · obtain ⟨s,hs⟩ := R.onto b
      exact ⟨right U s, by rw [tr_right,hs]⟩
  orbit := Y.sum_orbit
  piece := by
    rintro (a|b)
    · obtain ⟨lab,u,j,hj,hinj,htr⟩ := Y.piece a
      refine ⟨Sum.inl ∘ lab, Sum.inl ∘ u,j,congrArg Sum.inl hj,?_,?_⟩
      · exact fun s t h he => hinj s t h (Sum.inl.inj he)
      intro r hr i
      dsimp only [Function.comp_apply]
      rw [state_left, tr_left, htr r hr]
      rfl
    · refine ⟨Sum.inr, Sum.inr, b, rfl, fun _ _ _ h => Sum.inr.inj h,?_⟩
      intro r _ i
      rw [state_right, tr_right]

theorem with_odd {R : AttachRegular w (bound w) Q J} {q : Q} [Fintype U] [Fintype I]
    [Fintype Q] (Y : Pieces R q U I) (hg : Good w (fun _ => True)) :
    ∃ T K : Type, ∃ _ : Fintype T, ∃ _ : Fintype K, Nonempty (Rich w T K) := by
  obtain he | ho := Nat.even_or_odd (Fintype.card I)
  · have ho : Odd (Fintype.card (I ⊕ J)) := by
      rw [Fintype.card_sum]
      exact he.add_odd R.odd
    exact ⟨U ⊕ Q,I ⊕ J,inferInstance,inferInstance,⟨(Y.extra hg).finish ho⟩⟩
  · exact ⟨U,I,inferInstance,inferInstance,⟨Y.finish ho⟩⟩
end Pieces
end K2085.Attach
