import K228.EvalAtom

/-! Fixed-cut evaluation of a word.  The definition applies to every word,
with the translation-only product law valid when the first tail acts trivially. -/
noncomputable section
namespace K228.Word
universe u
variable {G : Type u} [Group G] [LinearOrder G] {C : Sys G}
open Eval

variable (d : Cut G)

def listEval : List (Atom C) → EV C d
  | [] => 1
  | a :: l => atomEval d a * listEval l

def eval (w : Word C) : EV C d := listEval d w.l * peg d w.g

theorem eval_tail (g : G) : eval d (tail g : Word C) = delta (tail g) := by
  simp [eval, listEval, peg]

theorem eval_single (a : Atom C) : eval d (single a) = atomEval d a := by
  simp [eval, listEval]

theorem eval_single_top (s : St d) (b : (C d).X) (f : (C d).X → G)
    (hf : Set.IsWF {z | f z ≠ 1}) :
    eval d (single (⟨d,s,b,f,hf⟩ : Atom C)) =
      Eval.delta (tail (s : G)) * Eval.reindex ((C d).lin s) ⟨b,fun x => tail (f x)⟩ *
        Eval.delta (tail (s:G)⁻¹) := by
  rw [eval_single, atomEval_top]
  rfl

theorem listEval_append (l k : List (Atom C)) :
    listEval d (l ++ k) = listEval d l * listEval d k := by
  induction l with
  | nil => simp [listEval]
  | cons a l ih => simp only [List.cons_append, listEval, ih, mul_assoc]

theorem listEval_map (s : St d) (l : List (Atom C)) :
    listEval d (l.map (move (s:G))) = eAct d s (listEval d l) := by
  induction l with
  | nil => simp [listEval]
  | cons a l ih => rw [List.map_cons, listEval, listEval, atomEval_move, ih, eAct_mul]

theorem listEval_move (g : G) (hg : g ∈ d.val) (l : List (Atom C)) :
    listEval d (l.map (move g)) = peg d g * listEval d l * peg d g⁻¹ := by
  let s : St d := ⟨g, d.val.le_normalizer hg⟩
  exact (listEval_map d s l).trans (eAct_of_mem d s hg _)

theorem listEval_reverse (l : List (Atom C)) :
    listEval d (l.reverse.map revA) = star (listEval d l) := by
  induction l with
  | nil => simp [listEval]
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, listEval_append, ih]
    simp [listEval, atomEval_rev]

theorem eval_norm (s : St d) (w : Word C) :
    eval d (norm (s:G) w) = eAct d s (eval d w) := by
  rw [eval, norm_l, norm_g, listEval_map, eval, eAct_mul]
  congr 1
  rw [peg, peg, eAct_delta, norm_eq, tail_mul, tail_mul]

theorem eval_norm_b (s : St d) (w : Word C) :
    (eval d (norm (s:G) w)).b = (C d).lin s (eval d w).b := by
  rw [eval_norm, eAct_b]

theorem eval_norm_f (s : St d) (w : Word C) (hb : (eval d w).b = 0)
    (z : (C d).X) : (eval d (norm (s:G) w)).f z =
      norm (if z = 0 then (s:G) else 1) ((eval d w).f (((C d).lin s).symm z)) := by
  rw [eval_norm, eAct_f d _ _ hb]

theorem eval_mul (w v : Word C) (h : w.g ∈ d.val) :
    eval d (w*v) = eval d w * eval d v := by
  rw [eval, mul_l, mul_g, listEval_append, listEval_move d _ h, ← peg_mul, eval, eval]
  simp only [mul_assoc, peg_cancel_left]

theorem eval_star (w : Word C) (h : w.g ∈ d.val) :
    eval d (star w) = star (eval d w) := by
  have hh : (star w).l = (w.l.reverse.map revA).map (move w.g⁻¹) := by
    simp [Function.comp_def]
  rw [eval, hh, star_g, listEval_move d _ (d.val.inv_mem h), listEval_reverse,
    eval, star_mul, star_peg, mul_assoc, inv_inv, peg_cancel, mul_one]

theorem eval_mul_star (w z : Word C) (h : w.g * z.g⁻¹ ∈ d.val) :
    eval d (w * star z) = eval d w * star (eval d z) := by
  have hh : (w * star z).l = w.l ++ (z.l.reverse.map revA).map (move (w.g * z.g⁻¹)) := by
    simp [Function.comp_def]
  rw [eval, hh, mul_g, star_g, listEval_append, listEval_move d _ h, listEval_reverse,
    eval, eval, star_mul, star_peg]
  simp only [mul_assoc]
  rw [peg_mul d _ (w.g * z.g⁻¹), inv_mul_cancel, peg_one, mul_one, ← peg_mul, mul_assoc]

theorem listEval_wf (l : List (Atom C)) : (listEval d l).WF := by
  induction l with
  | nil => exact wf_one
  | cons a l ih => exact (atomEval_wf d a).mul ih

theorem eval_wf (w : Word C) : Set.IsWF {z | (eval d w).f z ≠ 1} :=
  (listEval_wf d w.l).mul (wf_delta _)

theorem listEval_len_le (l : List (Atom C)) (z : (C d).X) :
    ((listEval d l).f z).len ≤ l.length := by
  induction l generalizing z with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [listEval, mul_f, len_mul, List.length_cons, Nat.add_comm l.length 1]
    exact Nat.add_le_add (atomEval_len d _ _) (ih _)

theorem listEval_len_lt (l : List (Atom C)) (h : ∃ a ∈ l, At d a) (z : (C d).X) :
    ((listEval d l).f z).len < l.length := by
  induction l generalizing z with
  | nil => simp at h
  | cons a l ih =>
    rw [listEval, mul_f, len_mul, List.length_cons, Nat.add_comm l.length 1]
    obtain ⟨e,he,ht⟩ := h
    rcases List.mem_cons.mp he with rfl | he
    · rw [atomEval_len_eq d e ht]
      exact Nat.add_lt_add_of_lt_of_le Nat.zero_lt_one (listEval_len_le d l _)
    · exact Nat.add_lt_add_of_le_of_lt (atomEval_len d _ _) (ih ⟨e,he,ht⟩ _)

theorem eval_len (w : Word C) (z : (C d).X) :
    ((eval d w).f z).len = ((listEval d w.l).f z).len := by
  rw [eval, mul_f, len_mul, peg, delta_f]
  split <;> simp [len]

theorem eval_len_le (w : Word C) (z : (C d).X) : ((eval d w).f z).len ≤ w.len := by
  rw [eval_len]
  exact listEval_len_le d w.l z

theorem eval_len_lt (w : Word C) (h : ∃ a ∈ w.l, At d a) (z : (C d).X) :
    ((eval d w).f z).len < w.len := by
  rw [eval_len]
  exact listEval_len_lt d w.l h z

theorem listEval_lower (l : List (Atom C)) (h : ∀ a ∈ l, ¬At d a) :
    listEval d l = delta (⟨l,1⟩ : Word C) := by
  induction l with
  | nil => exact delta_one.symm
  | cons a l ih =>
    rw [listEval, atomEval_other d _ (h _ List.mem_cons_self),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), ← delta_mul]
    congr 1
    have hm : move (C := C) (1 : G) = id := funext move_one
    apply Word.ext <;> simp [hm]

theorem eval_lower (w : Word C) (h : ∀ a ∈ w.l, ¬At d a) :
    eval d w = delta w := by
  rw [eval, listEval_lower d _ h, peg, ← delta_mul]
  congr 1
  ext <;> simp

end K228.Word
