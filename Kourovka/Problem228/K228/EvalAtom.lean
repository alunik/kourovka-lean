import K228.EvalCore
import K228.WordBase

/-! Evaluation of a single letter. -/
noncomputable section
namespace K228.Word
universe u
variable {G : Type u} [Group G] [LinearOrder G] {C : Sys G}
open Eval

abbrev EV (C : Sys G) (d : Cut G) := Eval (C d).X (Word C)

/-- A group element placed at the origin. -/
def peg (d : Cut G) (g : G) : EV C d := delta (tail g)

section
variable (d : Cut G)

@[simp] theorem peg_one : (peg d (1 : G) : EV C d) = 1 := by simp [peg]
@[simp] theorem star_peg (g : G) : star (peg d g : EV C d) = peg d g⁻¹ := by simp [peg]
theorem peg_mul (g k : G) : (peg d g : EV C d) * peg d k = peg d (g*k) := by
  simp [peg]
theorem peg_cancel (g : G) :
    (peg d g : EV C d) * peg d g⁻¹ = 1 := by rw [peg_mul, mul_inv_cancel, peg_one]

theorem peg_cancel_left (g : G) (p : EV C d) :
    peg d g⁻¹ * (peg d g * p) = p := by
  rw [← mul_assoc, peg_mul, inv_mul_cancel, peg_one, one_mul]

/-- The action on evaluated words of a normalizer element. -/
def eAct (s : St d) (p : EV C d) : EV C d :=
  peg d s * reindex ((C d).lin s) p * peg d (s : G)⁻¹

@[simp] theorem eAct_one (s : St d) :
    eAct d s (1 : EV C d) = 1 := by simp [eAct, peg_cancel]
theorem eAct_mul (s : St d) (p q : EV C d) :
    eAct d s (p*q) = eAct d s p * eAct d s q := by
  simp only [eAct, reindex_mul, mul_assoc, peg_cancel_left]

@[simp] theorem eAct_delta (s : St d) (w : Word C) :
    eAct d s (delta w) = delta (norm (s:G) w) := by
  simp only [eAct, reindex_delta, peg, norm_eq, delta_mul]

@[simp] theorem eAct_star (s : St d) (p : EV C d) :
    eAct d s (star p) = star (eAct d s p) := by simp [eAct, mul_assoc]

theorem eAct_comp (s r : St d) (p : EV C d) :
    eAct d (s*r) p = eAct d s (eAct d r p) := by
  have hr (l : (C d).X ≃+o (C d).X) (g : G) :
      reindex l (peg d g : EV C d) = peg d g := reindex_delta _ _
  simp only [eAct, map_mul, reindex_comp, reindex_mul, hr,
    Subgroup.coe_mul, mul_inv_rev, ← peg_mul, mul_assoc]

@[simp] theorem eAct_b (s : St d) (p : EV C d) :
    (eAct d s p).b = (C d).lin s p.b := by simp [eAct, peg]

theorem eAct_f (s : St d) (p : EV C d) (hb : p.b = 0) (z : (C d).X) :
    (eAct d s p).f z = norm (if z = 0 then (s:G) else 1) (p.f (((C d).lin s).symm z)) := by
  by_cases hz : z = 0 <;> simp [eAct, peg, mul_f, delta_f, reindex_f, hb, hz, norm_eq]

theorem eAct_of_mem (s : St d) (hs : (s:G) ∈ d.val) (p : EV C d) :
    eAct d s p = peg d s * p * peg d (s:G)⁻¹ := by
  rw [eAct, (C d).trivial s hs, reindex_id]

theorem eAct_wf (s : St d) (p : EV C d) (hp : p.WF) :
    (eAct d s p).WF :=
  ((wf_delta _).mul (hp.reindex _)).mul (wf_delta _)

theorem eAct_bound (s : St d) (p : EV C d) (n : ℕ) (hp : ∀ z, (p.f z).len ≤ n)
    (z : (C d).X) : ((eAct d s p).f z).len ≤ n := by
  have h (g : G) (x : (C d).X) : ((peg d g : EV C d).f x).len = 0 := by
    by_cases hx : x = 0 <;> simp [peg, delta_f, hx, len]
  simp only [eAct, mul_f, len_mul, h, zero_add, add_zero, reindex_f]
  exact hp _

/-- The coordinates tagged by a fixed subgroup, before changing the frame. -/
def raw (b : (C d).X) (f : (C d).X → G) : EV C d := ⟨b, fun x => tail (f x)⟩

open Classical in
def atomEval (a : Atom C) : EV C d :=
  if h : At d a then
    let p := raw (C := C) a.d a.b a.f
    eAct d (⟨a.r,h.2⟩ : St d) (h.1 ▸ p)
  else delta (single a)

theorem atomEval_top (s : St d) (b : (C d).X) (f : (C d).X → G)
    (hf : Set.IsWF {z | f z ≠ 1}) :
    atomEval d (⟨d,s,b,f,hf⟩ : Atom C) = eAct d s (raw d b f) := by
  have ha : At d (⟨d,s,b,f,hf⟩ : Atom C) := ⟨rfl, s.property⟩
  unfold atomEval
  rw [dite_eq_left ha]

theorem atomEval_other (a : Atom C) (h : ¬At d a) :
    atomEval d a = delta (single a) := by
  unfold atomEval
  rw [dite_eq_right h]

/-- Eliminate one dependent equality once for the subsequent top-atom arguments. -/
theorem onTop {P : Atom C → Prop} (a : Atom C) (h : At d a)
    (k : ∀ (s : St d) (b : (C d).X) (f : (C d).X → G)
      (hf : Set.IsWF {z | f z ≠ 1}), P ⟨d,s,b,f,hf⟩) : P a := by
  rcases a with ⟨e,r,b,f,hf⟩
  change e = d ∧ r ∈ St d at h
  obtain ⟨rfl, hr⟩ := h
  exact k ⟨r,hr⟩ b f hf

theorem atomEval_move (s : St d) (a : Atom C) :
    atomEval d (move s a) = eAct d s (atomEval d a) := by
  by_cases h : At d a
  · refine onTop d (P := fun a => atomEval d (move s a) = eAct d s (atomEval d a)) a h ?_
    intro r b f hf
    change atomEval d (⟨d,↑(s*r),b,f,hf⟩ : Atom C) = _
    rw [atomEval_top, atomEval_top, eAct_comp]
  · have hm : ¬At d (move s a) := by
      rintro ⟨hd, hr⟩
      change (s:G) * a.r ∈ St d at hr
      exact h ⟨hd, by simpa using (St d).mul_mem ((St d).inv_mem s.property) hr⟩
    rw [atomEval_other d _ hm, atomEval_other d _ h, eAct_delta, norm_single]

theorem atomEval_rev (a : Atom C) : atomEval d (revA a) = star (atomEval d a) := by
  by_cases h : At d a
  · refine onTop d (P := fun a => atomEval d (revA a) = star (atomEval d a)) a h ?_
    intro s b f hf
    rw [atomEval_top]
    unfold revA
    rw [atomEval_top, ← eAct_star]
    rfl
  · rw [atomEval_other d (revA a) h, atomEval_other d _ h, star_delta, star_single]

theorem atomEval_wf (a : Atom C) : (atomEval d a).WF := by
  by_cases h : At d a
  · refine onTop d (P := fun a => (atomEval d a).WF) a h ?_
    intro s b f hf
    rw [atomEval_top]
    apply eAct_wf
    exact hf.mono (fun z hz h' => hz (by change tail (f z) = (1 : Word C); rw [h', tail_one]))
  · rw [atomEval_other d _ h]
    exact wf_delta _

theorem atomEval_len_eq (a : Atom C) (h : At d a) (z : (C d).X) :
    ((atomEval d a).f z).len = 0 := by
  refine onTop d (P := fun a => ((atomEval d a).f z).len = 0) a h ?_
  intro s b f hf
  rw [atomEval_top]
  exact Nat.eq_zero_of_le_zero (eAct_bound d s _ 0 (fun x => le_rfl) z)

theorem atomEval_len (a : Atom C) (z : (C d).X) : ((atomEval d a).f z).len ≤ 1 := by
  by_cases h : At d a
  · rw [atomEval_len_eq d _ h]
    exact Nat.zero_le _
  · rw [atomEval_other d _ h, delta_f]
    split <;> simp [len]

end
end K228.Word
