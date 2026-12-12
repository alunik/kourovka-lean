import Caprace.Actions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Reconstructing the uppermost chain, with all of its side choices. -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Caprace.ExcTree
open Cost Stopping ListMass

variable {X : Finset ExcTree} {C : ℝ} {d R h : ℕ} {t : ExcTree}

def build (t : ExcTree) (x : Fin h → Choice R) :=
  chain t (List.ofFn (fun i => (x i).val))

def factors (X : Finset ExcTree) (w : ExcTree → ℝ) (j : ℕ) (x : Fin h → Choice R) :=
  ∏ i, localWt X w (j+i.val) (x i).val

theorem build_snoc (t : ExcTree) (x : Fin h → Choice R) (p : Choice R) :
    build t (Fin.snoc x p : Fin (h+1) → Choice R) = wrap (build t x) p.val := by
  unfold build
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

theorem factors_snoc (X : Finset ExcTree) (w : ExcTree → ℝ) (j : ℕ)
    (x : Fin h → Choice R) (p : Choice R) :
    factors X w j (Fin.snoc x p : Fin (h+1) → Choice R) =
      factors X w j x * localWt X w (j+h) p.val := by
  unfold factors
  rw [Fin.prod_univ_castSucc]
  simp

theorem forest_sides {s : Bool} {l r : List ExcTree}
    (ht : node s (l ++ t :: r) ∈ pool R) : (s,l,r) ∈ choices R := by
  have hl := (mem_pool_iff.mp ht).2
  simp only [word_node, words_append, words_cons, List.length_cons, List.length_nil,
    List.length_append] at hl
  change (s,l,r) ∈ (univ : Finset Bool) ×ˢ (forests R ×ˢ forests R)
  exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
    ⟨mem_forests (by dsimp only; omega), mem_forests (by dsimp only; omega)⟩⟩

theorem admissible_child (hX : Admitted d R X) {w : ExcTree → ℝ} (hw : ∀ t, 0 ≤ w t)
    {s : Bool} {l r : List ExcTree} (hl : maxHeight l < t.height)
    (hr : maxHeight r < t.height) (hc : node s (l ++ t :: r) ∈ counted X height w ε) :
    t ∈ counted X height w ε ∧ allowed X w t.height (s,l,r) := by
  have ht : (node s (l ++ t :: r)).height = t.height + 1 :=
    height_wrap (p := (s,l,r)) ⟨hl,hr⟩
  obtain ⟨hx, hz⟩ := mem_filter.mp hc
  rw [ht] at hz
  have hh := (hX _ hx).2.2 s _ rfl
  refine ⟨mem_filter.mpr ⟨hh t (by simp) (Nat.ne_of_gt (lt_of_le_of_lt
    (Nat.zero_le _) hl)), (level_mono X height hw (Nat.le_succ _)).trans hz⟩,
    hz, ⟨hl, ?_⟩, ⟨hr, ?_⟩⟩
  · intro u hu; exact hh u (List.mem_append_left _ hu)
  · intro u hu; exact hh u (List.mem_append_right _ (List.mem_cons_of_mem _ hu))

/-- Each counted tree is a continuation of a counted seed, with strictly
lower side lists and with their full costs accounted for. -/
theorem obtain_base (hX : Admitted d R X)
    (hc : t ∈ counted X height (wt C d) ε) :
    ∃ b ∈ bases X (wt C d), ∃ k : ℕ, ∃ x : Fin k → Choice R,
      t = build b x ∧ t.height = b.height+k ∧
      (∀ i, Low (b.height+i.val) (x i).val) ∧
      ∀ h, atWt C d t h = atWt C d b (k+h) * factors X (wt C d) b.height x := by
  induction t using (measure height).wf.induction with
  | h t ih =>
    by_cases hs : IsSeed t
    · have hn : Nonempty (Choice R) := inferInstance
      refine ⟨t,mem_filter.mpr ⟨hc,hs⟩,0,Fin.elim0,?_,rfl,fun i => i.elim0,?_⟩
      · simp [build]
      · simp [factors]
    cases t with
    | bstep r =>
      have := ht_pos hX (mem_filter.mp hc).1
      exact False.elim (this rfl)
    | node s xs =>
      have hlead : UniqueLeader xs := not_not.mp hs
      obtain ⟨l,t,r,rfl,hl,hr⟩ := hlead
      have ht : (node s (l ++ t :: r)).height = t.height+1 :=
        height_wrap (p := (s,l,r)) ⟨hl,hr⟩
      obtain ⟨hc',ha⟩ := admissible_child hX (wt_nonneg C d) hl hr hc
      obtain ⟨b, hb, k, x, hx, hj, hlo, hw⟩ := ih t (show t.height < (node s (l ++ t :: r)).height by omega) hc'
      let p : Choice R := ⟨(s,l,r),forest_sides (hX _ (mem_filter.mp hc).1).1⟩
      refine ⟨b,hb,k+1,(Fin.snoc x p : Fin (k+1) → Choice R),?_,by omega,?_,?_⟩
      · rw [build_snoc, ← hx]; rfl
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [Fin.snoc_last, Fin.val_last, ← hj] using
            (show Low t.height p.val from ⟨hl,hr⟩)
        · simpa using hlo i
      · intro h
        rw [factors_snoc, ← hj]
        have hlw : localWt X (wt C d) t.height p.val = localCost (wt C d) p.val :=
          ite_eq_left ha
        have hp : atWt C d (node s (l ++ t :: r)) h =
            G * mass (wt C d) l * atWt C d t (h+1) * mass (wt C d) r := by
          unfold atWt
          rw [weightAt_leader hl hr, exp4]
          rfl
        rw [hp, hlw, hw, show k + 1 + h = k + (h+1) by omega]
        simp only [localCost, p]
        ring

end Caprace.ExcTree
