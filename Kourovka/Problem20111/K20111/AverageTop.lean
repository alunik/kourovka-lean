import K20111.AverageSeries
import K20111.Symbols

/-! The choice of an extremal term and its exact average. -/
noncomputable section
namespace K20111.Average
open MvPowerSeries Finset

variable {i : Bool} {m l d L : ℕ} {f : R} {a : Exp}

structure Top (i : Bool) (d : ℕ) (f : R) (a : Exp) : Prop where
  degree : a.degree = d
  nz : coeff a f ≠ 0
  lt : ∀ e ∈ terms (d+1) f, e ≠ a → e (!i) < a (!i)

lemma top_exists (i : Bool) (hf : O d f) (h : (terms (d+1) f).Nonempty) :
    ∃ a, Top i d f a := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (fun e => e (!i)) h
  have heq (e) (he : e ∈ terms (d+1) f) : e.degree = d := by
    obtain ⟨hlt, hn⟩ := mem_terms.mp he
    exact le_antisymm (Nat.le_of_lt_succ hlt) (le_of_not_gt fun hl => hn (kill hf hl))
  refine ⟨a, heq a ha, (mem_terms.mp ha).2, ?_⟩
  intro e he hne
  apply lt_of_le_of_ne (hmax e he)
  intro hsame
  have heq' := (heq e he).trans (heq a ha).symm
  rw [deg i e, deg i a, hsame] at heq'
  have hi := Nat.add_right_cancel heq'
  apply hne
  ext j
  rcases (show j = i ∨ j = !i by cases i <;> cases j <;> simp) with h|h
  · exact h.symm ▸ hi
  · rw [h]; exact hsame

lemma Top.avg_part (ha : Top i d f a) (hm : 2 ≤ m)
    {B : ℕ} (hb : B + a (!i) + 1 = Fintype.card (Idx l)) (A : ℕ) (c : k) :
    avg i hm l (term i c A B * part (d+1) f) =
      C (c * coeff a f) * X i ^ (A+a i) * disc i m l := by
  have hmemb : a ∈ terms (d+1) f := mem_terms.mpr ⟨by rw [ha.degree]; omega, ha.nz⟩
  rw [part, mul_sum, map_sum, sum_eq_single_of_mem a hmemb]
  · rw [mono_term i, term_mul, avg_term, trace_short i hm (by omega), ite_eq_left hb.symm]
  intro e he hne
  have := ha.lt e he hne
  rw [mono_term i, term_mul, avg_term, trace_short i hm (by omega), ite_eq_right (by omega),
    mul_zero]

lemma Top.avg_power (ha : Top i d f a) (hm : 2 ≤ m)
    {B : ℕ} (hb : B + a (!i) + 1 = Fintype.card (Idx l)) (A : ℕ)
    {c : k} (hc : c ≠ 0) (hd : Lead i L c (disc i m l)) :
    O (A + a i + L + 1) (avg i hm l
      (term i ((coeff a f * c)⁻¹) A B * part (d+1) f) - X i ^ (A + a i + L)) := by
  rw [ha.avg_part hm hb]
  let t := (coeff a f * c)⁻¹ * coeff a f
  have ht : t*c = 1 := by
    dsimp [t]; rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha.nz hc)]
  have h₀ := ((ox i (A+a i)).mul_left (C t)).mul (show O (L+1)
    (disc i m l - C c * X i ^ L) from hd)
  rw [← Nat.add_assoc, mul_sub, show C t * X i ^ (A+a i) * (C c * X i ^ L) =
      X i ^ (A+a i+L) by
    rw [pow_add _ (A+a i) L, mul_mul_mul_comm, ← map_mul, ht, map_one, one_mul]] at h₀
  exact h₀

lemma initial (g : G) (hg : g ≠ 1) :
    ∃ d : ℕ, 2 ≤ d ∧ level d g ∧ ∃ j, (terms (d+1) (disp g j)).Nonempty := by
  classical
  let P (n : ℕ) := ∃ (j : Bool) (e : Exp), e.degree = n ∧ coeff e (disp g j) ≠ 0
  have hex : ∃ n, P n := by
    by_contra h
    apply hg
    apply G.ext_apply
    intro j
    rw [G.one_apply, ← sub_eq_zero]
    apply MvPowerSeries.ext
    intro e
    rw [map_zero]
    by_contra hc
    exact h ⟨e.degree,j,e,rfl,hc⟩
  let d := Nat.find hex
  obtain ⟨j,e,he,hc⟩ := (show P d from Nat.find_spec hex)
  refine ⟨d, ?_, ?_, j, e, mem_terms.mpr ⟨by omega,hc⟩⟩
  · exact le_of_not_gt fun h => hc (kill (deep_disp g j) (by omega))
  · intro t
    apply nat_le_order
    intro a h
    by_contra hne
    exact Nat.find_min hex h ⟨t,a,rfl,hne⟩

lemma part_symbol {g : G} (hl : level d g) :
    symbol d g (fun j => part (d+1) (disp g j)) := by
  refine ⟨fun j => ?_, fun j => rem_ord (d+1) (disp g j)⟩
  simpa only [sub_sub_cancel] using
    (hl j).sub ((rem_ord (d+1) (disp g j)).mono (Nat.le_succ _))

end K20111.Average
