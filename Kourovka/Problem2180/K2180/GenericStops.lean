import K2180.GenericBarrier

/-! Full barrier selection. Intervals on each side of every source are
unchanged by the generic replacement. Their fixed points bound the entire
word orbit and keep every intermediate position away from controllers. -/
noncomputable section
namespace K2180.Generic
open Set History Ports Fibers Local
open K2179.Localized (Site shift)
open scoped Classical

variable {α β κ : Type} {d : ℕ} {s : Tuple d} {a : Fin d} {C : κ → Chart}
  {p : Unit → Line} {T U : Sites} {A E : Pattern α} {w : Word d} {H R : ℝ}
  {N : ℤ} {r₀ : ℕ}

lemma centers_apart (P : Pair T N r₀) (i j : P.U.T) (h : i ≠ j) :
    center i + 10 * P.k < center j ∨ center j + 10 * P.k < center i := by
  rcases P.wide i i.property j j.property (fun e => h (Subtype.ext e)) with e|e
  · left; unfold center; exact_mod_cast e
  · right; unfold center; exact_mod_cast e

lemma controller_gap (P : Pair T N r₀) (hk : 0 ≤ (P.k : ℝ)) (i : P.U.T) (j : P.V.T) :
    center i + P.k ≤ center j ∨ center j + P.k ≤ center i := by
  have hj : shift (-P.k) j ∈ P.U.T := by
    exact (show j.val ∈ shifted P.U.T P.k from (Set.ext_iff.mp P.offset j.val).mp j.property)
  let u : P.U.T := ⟨shift (-P.k) j,hj⟩
  have hu : center u = center j - P.k ∨ center u = center j + P.k := by
    cases e : j.val.2 <;> simp [center,u,shift,e,sub_eq_add_neg]
  by_cases h : i = u
  · subst i
    rcases hu with hu|hu
    · left; linarith
    · right; linarith
  rcases centers_apart P i u h with h'|h'
  · left; rcases hu with hu|hu <;> linarith
  · right; rcases hu with hu|hu <;> linarith

lemma scale (P : Pair T N r₀) (hN : 100 * (H + R + 10) < (N : ℝ)) :
    100 * (H + R + 10) < (P.k : ℝ) := lt_trans hN (by exact_mod_cast P.far)

/-- Chosen before the sites and the generic value. -/
theorem common_budget (hs : ∀ b, Law (s b)) (w : Word d) :
    ∃ M : ℝ, 4 ≤ M ∧ ∀ b ∈ w, ∀ y, |signed s b y - y| ≤ M := by
  induction w with
  | nil => exact ⟨4,le_rfl,by simp⟩
  | cons b w ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨N,_,hn⟩ := (signed_rule hs b).bounded
    refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
    intro j hj y
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (hn y).trans (le_max_right _ _)
    · exact (hm j hj y).trans (le_max_left _ _)

lemma local_displacement {M : ℝ} (hM : 4 ≤ M) (t : Site) (x y : ℝ)
    (hx : x ∈ Ioo (center t - 2) (center t + 2))
    (hy : y ∈ Ioo (center t - 2) (center t + 2)) : |x-y| ≤ M :=
  abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem replacement_budget {u v : U.T → Line} {M : ℝ}
    (h : Carries (Pattern.ports U A E) (s a) u) (hM : 4 ≤ M)
    (hm : ∀ b ∈ w, ∀ y, |signed s b y - y| ≤ M) :
    K2179.Barriers.Budget (signed (replace s a (Pattern.ports U A E) u v)) w (w.length * M) := by
  refine K2179.Barriers.budget_of_letters (by linarith : 0 ≤ M) ?_ le_rfl
  intro b hb y
  by_cases hy : y ∈ portSet (Pattern.ports U A E) a b
  · rcases b with ⟨b,_|_⟩
    · obtain ⟨he,hh⟩ := hy
      change b = a at he
      subst b
      obtain ⟨⟨t,j⟩,z,rfl⟩ : Recursion.Hit (Pattern.ports U A E).output y := hh
      change (|(replace s a (Pattern.ports U A E) u v a)⁻¹ _ - _| ≤ M)
      rw [replace,Function.update_self,(h.changed v).inv]
      exact local_displacement hM t _ _ (in_window t _ (A.inside j _)) (in_window t _ (E.inside j _))
    · obtain ⟨he,hh⟩ := hy
      change b = a at he
      subst b
      obtain ⟨⟨t,j⟩,z,rfl⟩ : Recursion.Hit (Pattern.ports U A E).input y := hh
      change (|replace s a (Pattern.ports U A E) u v a _ - _| ≤ M)
      rw [replace,Function.update_self,h.changed]
      exact local_displacement hM t _ _ (in_window t _ (E.inside j _)) (in_window t _ (A.inside j _))
  rw [replace_fixed h v b y hy]
  exact hm b hb y

namespace Insertion
variable (D : Insertion s a (common (Pattern.ports U A E)) C p)

lemma budget {M : ℝ} (hM : 4 ≤ M) (hm : ∀ b ∈ w, ∀ y, |signed s b y - y| ≤ M) :
    K2179.Barriers.Budget (signed D.base) w (w.length * M) :=
  replacement_budget (a := a) (s := s) (U := U) (A := A) (E := E)
    (u := fun _ => p ()) (v := fun _ => assigned D.f ()) D.carry hM hm

lemma fixed_near (witness : K2179.Barriers.Witnesses (signed s) w H) (z : ℝ)
    (sep : ∀ t : U.T, Disjoint (Icc z (z + H)) (Ioo (center t - 2) (center t + 2))) :
    ∃ y ∈ Icc z (z + H), eval D.base w y = y := by
  have hm : K2179.Barriers.Matches (signed s) (signed D.base) w (Icc z (z + H)) := by
    intro b _ y hy
    have hn : y ∉ portSet (common (Pattern.ports U A E)) a b := by
      intro hit
      obtain ⟨t,ht⟩ := port_window A E b y hit
      exact disjoint_left.mp (sep t) hy ht
    exact (replace_fixed D.carry (assigned D.f) b y hn).symm
  obtain ⟨y,hy,he⟩ := witness.fixed z hm
  refine ⟨y,hy,?_⟩
  rw [apply_eval]
  exact he

variable (P : Pair T N r₀) (G : Insertion s a (common (Pattern.ports P.U A E)) C p)

structure Safe (w : Word d) (R H : ℝ) extends G.Stops w R where
  outer : ∀ t : P.U.T, center t - (H + R + 3) ≤ l t ∧ r t ≤ center t + (H + R + 3)
  far : ∀ t : P.U.T, ∀ j : P.V.T, Disjoint (Ioo (l t - R) (r t + R))
    (Ioo (center j - 3) (center j + 3))

theorem safe_exists (hH : 0 ≤ H) (hR : 0 ≤ R) (hN : 100 * (H + R + 10) < (N : ℝ))
    (witness : K2179.Barriers.Witnesses (signed s) w H)
    (budget : K2179.Barriers.Budget (signed G.base) w R) :
    Nonempty (Safe P G w R H) := by
  have hk := scale P hN
  have left (i : P.U.T) : ∃ y ∈ Icc (center i - (H + R + 3))
      (center i - (H + R + 3) + H), eval G.base w y = y := by
    apply G.fixed_near witness
    intro t
    apply disjoint_left.mpr
    rintro y ⟨yl,yr⟩ ⟨tl,tr⟩
    by_cases he : i = t
    · subst t; linarith
    rcases centers_apart P i t he with h|h <;> linarith
  have right (i : P.U.T) : ∃ y ∈ Icc (center i + R + 3)
      (center i + R + 3 + H), eval G.base w y = y := by
    apply G.fixed_near witness
    intro t
    apply disjoint_left.mpr
    rintro y ⟨yl,yr⟩ ⟨tl,tr⟩
    by_cases he : i = t
    · subst t; linarith
    rcases centers_apart P i t he with h|h <;> linarith
  choose l hl fl using left
  choose r hr fr using right
  have bounds (i : P.U.T) : center i - (H + R + 3) ≤ l i ∧ r i ≤ center i + (H + R + 3) :=
    ⟨(hl i).1,by linarith [(hr i).2]⟩
  refine ⟨⟨⟨l,r,budget,fl,fr,?_,?_⟩,bounds,?_⟩⟩
  · intro i j h
    apply disjoint_left.mpr
    rintro y ⟨il,ir⟩ ⟨jl,jr⟩
    obtain ⟨i₁,i₂⟩ := bounds i
    obtain ⟨j₁,j₂⟩ := bounds j
    rcases centers_apart P i j h with e|e <;> linarith
  · intro i
    exact ⟨by linarith [(hl i).2],by linarith [(hr i).1]⟩
  · intro i j
    apply disjoint_left.mpr
    rintro y ⟨il,ir⟩ ⟨jl,jr⟩
    obtain ⟨i₁,i₂⟩ := bounds i
    change l i - R < y at il
    change y < r i + R at ir
    rcases controller_gap P (by linarith) i j with e|e <;> linarith

end Insertion
end K2180.Generic
