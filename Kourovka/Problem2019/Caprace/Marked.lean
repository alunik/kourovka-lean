import Caprace.MarkedContext
import Caprace.Lag

/-!
# Prescribed targets and earlier marked addresses

For a fixed reference forest the extracted digits recover the actual forest
in height order. When the current marked address is avoided, the digit at
any position of the auxiliary trajectory determines the extracted digit,
given the earlier ones. The same argument applies to a position forced by
a collision with a strictly earlier marked address.
-/

noncomputable section
open scoped Classical

namespace Caprace.Spine.Context
open Probe

variable {n R H t k l N : ℕ} {σ : ℕ → Bool} {E W W' : Forest n R}
  {x x' : Ray (fun i => width n σ (l+i)) k} {hR : H+(l+k) ≤ R}

variable (C : Context n R H σ)

def visit (A : Word n H σ) (t : ℕ) (W : Forest n R) :=
  readPerm (C.model.law t W) A (C.model.out t W)

theorem visit_history (A : Word n H σ) (h : W.history (H+t) = W'.history (H+t)) :
    C.visit A t W = C.visit A t W' := by
  rw [visit,visit,C.law_history h,C.out_history h]

theorem trunc_visit (A : Word n H σ) (W : Forest n R) (h : t ≤ k) :
    trunc h (C.visit A k W) = C.visit A t W := by
  exact (trunc_read (C.real W) A h _).trans
    (congrArg (readPerm (C.model.law t W) A) (C.trunc_out W h))

theorem trunc_markPos (W : Forest n R) (h : t ≤ k) :
    trunc h (C.markPos k W) = C.markPos t W :=
  trunc_pos (C.real W) C.z h (C.model.pre k W)

theorem linked_unmarked (h : (C.plan hR).Linked W E x) {a : Address n R}
    (ht : H+t ≤ R) (ha : a.height = H+t) (hne : a ≠ C.mark ht W) :
    C.real W a = C.real E a := by
  apply C.linked_other h
  intro i hi
  have hh := congrArg Address.height hi
  rw [C.mark_height,ha] at hh
  have he : l+i.val = t := Nat.add_left_cancel hh
  have hm : C.mark (t:=l+i.val) (by omega) W = C.mark ht W := by congr
  exact hne (hi.symm.trans hm)

theorem linked_agree (h : (C.plan hR).Linked W E x) (h' : (C.plan hR).Linked W' E x')
    (hp : W.history (H+t) = W'.history (H+t))
    (ht : H+t ≤ R) (a : Address n R) (ha : a.height ≤ H+t) (hne : a ≠ C.mark ht W) :
    C.real W a = C.real W' a := by
  rcases ha.eq_or_lt with ha | ha
  · have hn : a ≠ C.mark ht W' := by rwa [← C.mark_history ht hp]
    exact (C.linked_unmarked h ht ha hne).trans (C.linked_unmarked h' ht ha hn).symm
  · exact Forest.history_eq_iff.mp (Forest.splice_history_eq C.initial H hp) a ha

theorem linked_read (h : (C.plan hR).Linked W E x) (h' : (C.plan hR).Linked W' E x')
    (hp : W.history (H+t) = W'.history (H+t)) (ht : H+(t+1) ≤ R)
    {U A B : Word n H σ} (hu : U = A ++ B) (ha : ¬ C.model.uses U t W) :
    C.visit A (t+1) W = readPerm (C.model.law (t+1) W') A (C.model.out (t+1) W) := by
  apply read_congr (D:=C.real W) (E:=C.real W') A (C.model.out (t+1) W) ht
  intro i hi a e b hv
  rw [C.trunc_out]
  have hle := e.1.property
  have hh : H+t ≤ R := by omega
  apply C.linked_agree h h' hp hh (C.probe hi W a e)
  · rw [C.probe_height]
    omega
  intro he
  have hd := congrArg Address.height he
  rw [C.probe_height,C.mark_height] at hd
  have hi' : i.val = t := by omega
  have he' : C.probe hh W a e = C.mark hh W := by
    have hh' : C.probe hi W a e = C.probe hh W a e := by congr
    exact hh'.symm.trans he
  exact ha (C.current_use (b:=b++B) (by rw [hu,hv]; simp) hh he')

/-- On avoiding the mark, fixing any one output digit fixes the corresponding
fresh input digit once the preceding digits have been fixed. -/
theorem recover (h : (C.plan hR).Linked W E x) (h' : (C.plan hR).Linked W' E x')
    (i : Fin k) (hp : W.history (H+(l+i.val)) = W'.history (H+(l+i.val)))
    {U A B : Word n H σ} (hu : U = A ++ B) (ha : C.avoids U l k W)
    (he : C.visit A (l+k) W (Fin.natAdd l i) = C.visit A (l+k) W' (Fin.natAdd l i)) :
    x i = x' i := by
  let t := l+i.val
  have ht : t+1 ≤ l+k := by unfold t; omega
  have hv : C.visit A (t+1) W = C.visit A (t+1) W' := by
    have hp' := C.visit_history A hp
    rw [← C.trunc_visit A W ht,← C.trunc_visit A W' ht]
    funext j
    induction j using Fin.lastCases with
    | last => exact he
    | cast j =>
      have ht' : l+i.val ≤ l+k := by omega
      rw [← C.trunc_visit A W ht',← C.trunc_visit A W' ht'] at hp'
      exact congrFun hp' j
  rw [C.linked_read h h' hp (by omega) hu (ha _ (by omega) (by omega))] at hv
  have hq := (readPerm (C.model.law (t+1) W') A).injective hv
  rw [← C.trunc_out W ht,← C.trunc_out W' ht] at hq
  rw [← C.linked_digit h i,← C.linked_digit h' i]
  exact congrFun hq (Fin.last t)

theorem goal_digit {b : Kind} (hb : b ≠ .ret) (i : Fin k)
    (hp : W.history (H+i.val) = W'.history (H+i.val)) :
    C.model.goal b k W i = C.model.goal b k W' i := by
  have he := Forest.splice_history_eq C.initial H hp
  cases b
  · exact (hb rfl).elim
  · exact congrArg (C.v i.val) he
  · exact congrArg (C.target i.val) he

theorem target_one {b : Kind} (hb : b ≠ .ret) (U : Word n H σ) (E : Forest n R)
    (P : Forest n R → Prop) (hR : H+(l+k) ≤ R) :
    Ray.OnePrefix k (fun x => ∃ W, (C.plan hR).Linked W E x ∧
      P W ∧ C.model.event b U (l+k) W ∧ C.avoids U l k W) := by
  rintro x x' ⟨W,h,_,he,ha⟩ ⟨W',h',_,he',_⟩ i
  induction i using (wellFounded_lt (α := Fin k)).induction with
  | h i ih =>
    intro _
    have hp : W.history (H+(l+i.val)) = W'.history (H+(l+i.val)) := by
      rw [← Nat.add_assoc]
      exact h.current h' i (fun j hj => ih j hj j.isLt)
    apply C.recover h h' i hp (A:=U) (B:=[]) (List.append_nil U).symm ha
    unfold visit
    rw [he.2,he'.2]
    exact C.goal_digit hb (Fin.natAdd l i) hp

theorem width_pos (hd : 401 ≤ n+1) (σ : ℕ → Bool) (t : ℕ) :
    0 < width n σ t := by
  unfold width size
  split <;> omega

theorem width_q (σ : ℕ → Bool) (t : ℕ) :
    Rates.q (n+1) ≤ (width n σ t : ℝ) := by
  simp only [width,size,Rates.q,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  split <;> simp

theorem raw_target (hd : 401 ≤ n+1) (hR : H+C.limit ≤ R) : C.RawTarget := by
  intro b hb U l k hk P hp
  have hR' : H+(l+k) ≤ R := by omega
  let _ : Nonempty (Ray (fun i => width n σ (l+i)) k) :=
    ⟨fun i => ⟨0,width_pos hd _ _⟩⟩
  apply (C.plan hR').probability _ P (fun W E hw h => hp W E hw.1 h)
  intro E _
  exact (C.target_one hb U E P hR').prob le_rfl (Rates.q_pos hd) (fun i _ => width_q σ (l+i))

def inputWord (a : Word n H σ) (e : Signed (Alpha n H σ)) : Word n H σ :=
  if e.2 then a ++ [e] else a

theorem input_prefix (a : Word n H σ) (e : Signed (Alpha n H σ)) (b : Word n H σ) :
    ∃ B, a ++ e::b = inputWord a e ++ B := by
  unfold inputWord
  split
  · exact ⟨b,by simp⟩
  · exact ⟨e::b,rfl⟩

theorem probe_eq (ht : H+t ≤ R) (W : Forest n R)
    (a : Word n H σ) (e : Signed (Alpha n H σ)) :
    C.probe ht W a e = addr ht e.1 (C.visit (inputWord a e) t W) := by
  obtain ⟨y,b⟩ := e
  cases b
  · rfl
  · unfold probe query
    change addr ht y (post (C.model.law t W) (y,true) (C.visit a t W)) =
      addr ht y (C.visit (a ++ [(y,true)]) t W)
    rw [visit,visit,readPerm_append]
    rfl

theorem markPos_earlier (s : ℕ) (hp : W.history (H+t) = W'.history (H+t))
    (j : Fin s) (hj : j.val < t) :
    C.markPos s W j = C.markPos s W' j := by
  have hp' := Forest.history_eq_of_le hp (show H+(j.val+1) ≤ H+t by omega)
  have he := C.markPos_history hp'
  rw [← C.trunc_markPos W (show j.val+1 ≤ s from j.isLt),
    ← C.trunc_markPos W' (show j.val+1 ≤ s from j.isLt)] at he
  exact congrFun he (Fin.last j.val)

theorem stale_one (U : Word n H σ) (E : Forest n R) (P : Forest n R → Prop)
    (hR : H+(l+k) ≤ R) (m : ℕ) :
    Ray.OnePrefix k (fun x => ∃ W, (C.plan hR).Linked W E x ∧
      P W ∧ C.avoids U l k W ∧ C.staleAt U l (l+k) m W) := by
  rintro x x' ⟨W,h,_,ha,a,e,b,s,ht,hs,hU,hm,_,hst,he⟩
    ⟨W',h',_,_,a',e',b',s',_,hs',hU',hm',_,_,he'⟩ i
  obtain ⟨heq,hrest⟩ := List.append_inj (hU.symm.trans hU') (hm.trans hm'.symm)
  subst a'
  obtain ⟨rfl,rfl⟩ := List.cons.inj hrest
  have hl := congrArg Address.height he
  have hl' := congrArg Address.height he'
  rw [C.probe_height,C.mark_height] at hl hl'
  have heq : s' = s := by omega
  subst s'
  obtain ⟨B,hB⟩ := input_prefix a e b
  rw [C.probe_eq] at he he'
  induction i using (wellFounded_lt (α := Fin k)).induction with
  | h i ih =>
    intro _
    have hp : W.history (H+(l+i.val)) = W'.history (H+(l+i.val)) := by
      rw [← Nat.add_assoc]
      exact h.current h' i (fun j hj => ih j hj j.isLt)
    apply C.recover h h' i hp (hU.trans hB) ha
    exact lag_digit ht hs hst e.1 C.z.1 C.top _ _ (C.markPos s W) (C.markPos s W') he he'
      (Nat.add_lt_add_left i.isLt l) (C.markPos_earlier s hp)

theorem raw_stale (hd : 401 ≤ n+1) (hR : H+C.limit ≤ R) : C.RawStale N := by
  intro U hlen l k hk P hp
  have hR' : H+(l+k) ≤ R := by omega
  let _ : Nonempty (Ray (fun i => width n σ (l+i)) k) :=
    ⟨fun i => ⟨0,width_pos hd _ _⟩⟩
  apply (C.plan hR').probability _ P (fun W E hw h => hp W E hw.1 h)
  intro E _
  let Q (m : Fin N) (x : Ray (fun i => width n σ (l+i)) k) :=
    ∃ W, (C.plan hR').Linked W E x ∧ P W ∧ C.avoids U l k W ∧ C.staleAt U l (l+k) m.val W
  have hc := Ray.cover_prob Q (E := fun x => ∃ W, (C.plan hR').Linked W E x ∧
    P W ∧ C.avoids U l k W ∧ C.stale U l (l+k) W) ?_
    (fun m => C.stale_one U E P hR' m.val) le_rfl (Rates.q_pos hd) (fun i _ => width_q σ (l+i))
  · simpa using hc
  · rintro x ⟨W,h,hw,ha,i,hi⟩
    have hl : i < N := by
      obtain ⟨a,e,b,_,_,_,hu,hi,_⟩ := hi
      rw [hu,List.length_append,List.length_cons] at hlen
      omega
    exact ⟨⟨i,hl⟩,W,h,hw,ha,hi⟩

end Caprace.Spine.Context
