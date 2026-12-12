import Caprace.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Finite averages and repeated uniform probes

We keep the forest and ray spaces finite. The high moment is obtained by
averaging over independent draws with replacement. All inequalities involving
prior histories use unnormalised masses, so empty histories need no exception.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace Caprace

variable {Ω R T : Type*} [Fintype Ω] [Fintype R] [Fintype T]

def uMean (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / (Fintype.card Ω : ℝ)

theorem uMean_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    uMean f ≤ uMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem uMean_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ uMean f :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (by positivity)

@[simp] theorem uMean_const [Nonempty Ω] (c : ℝ) : uMean (fun _ : Ω => c) = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [uMean, mul_comm, hc]

theorem uMean_mul (c : ℝ) (f : Ω → ℝ) :
    uMean (fun ω => f ω * c) = uMean f * c := by
  unfold uMean
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

theorem uMean_comm (f : Ω → R → ℝ) :
    uMean (fun ω => uMean (f ω)) = uMean (fun r => uMean (fun ω => f ω r)) := by
  unfold uMean
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

theorem uProb_eq_uMean (P : Ω → Prop) : uProb P = uMean (fun ω => if P ω then 1 else 0) := rfl

theorem uProb_nonneg (P : Ω → Prop) : 0 ≤ uProb P := by
  rw [uProb_card]
  positivity

theorem uProb_le_one [Nonempty Ω] (P : Ω → Prop) : uProb P ≤ 1 := by
  rw [uProb_card, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Finset.card_le_univ _

theorem uMean_prod (f : Ω × R → ℝ) :
    uMean f = uMean (fun ω => uMean (fun r => f (ω, r))) := by
  unfold uMean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div,
    div_div, mul_comm (Fintype.card R : ℝ)]

theorem uProb_prod (P : Ω × R → Prop) :
    uProb P = uMean (fun ω => uProb (fun r => P (ω, r))) :=
  uMean_prod (fun z => if P z then 1 else 0)

theorem uProb_gate (E : Ω → Prop) (P : Ω → R → Prop) :
    uProb (fun z : Ω × R => E z.1 ∧ P z.1 z.2) =
      uMean (fun ω => if E ω then uProb (P ω) else 0) := by
  rw [uProb_prod]
  congr 1
  funext ω
  by_cases h : E ω <;> simp [h, uProb]

theorem uProb_fibers (X : Ω → T) (P : Ω → Prop) :
    (∑ t, uProb (fun ω => X ω = t ∧ P ω)) = uProb P := by
  unfold uProb
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro ω _
  by_cases h : P ω <;> simp [h]

theorem uProb_cond_fibers (X : Ω → T) (E : Ω → Prop) (P : Ω → R → Prop) {b : ℝ}
    (h : ∀ t, uProb (fun z : Ω × R => X z.1 = t ∧ E z.1 ∧ P z.1 z.2) ≤
      uProb (fun ω => X ω = t ∧ E ω) * b) :
    uProb (fun z : Ω × R => E z.1 ∧ P z.1 z.2) ≤ uProb E * b := by
  rw [← uProb_fibers (fun z : Ω × R => X z.1), ← uProb_fibers X E, Finset.sum_mul]
  exact Finset.sum_le_sum fun t _ => h t

/-- Joint acceptance of independent uniform draws with replacement. -/
theorem uProb_forall_fin (P : R → Prop) (j : ℕ) :
    uProb (fun w : Fin j → R => ∀ i, P (w i)) = uProb P ^ j := by
  have hp := Fintype.prod_sum (κ := fun _ : Fin j => R)
    (fun _ r => if P r then (1 : ℝ) else 0)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  unfold uProb
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow, hp]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [Finset.prod_ite_zero]
  by_cases hw : ∀ i, P (w i) <;> simp [hw]

/-- Apply the power identity before averaging over the forest. -/
theorem uMean_probe_power (P : Ω → R → Prop) (j : ℕ) (G : Ω → ℝ) :
    uMean (fun ω => uProb (P ω) ^ j * G ω) =
      uMean (fun w : Fin j → R =>
        uMean (fun ω => if ∀ i, P ω (w i) then G ω else 0)) := by
  rw [uMean_comm (fun (w : Fin j → R) ω => if ∀ i, P ω (w i) then G ω else 0)]
  congr 1
  funext ω
  rw [← uProb_forall_fin, uProb_eq_uMean, ← uMean_mul]
  simp

/-- The hypothesis is the next-probe bound in joint probability form. The
histories of earlier successful probes need not be independent of each other. -/
theorem uMean_moment_le [Nonempty Ω] (P : Ω → R → Prop) (m : ℕ) (b : ℝ)
    (hb : 0 ≤ b)
    (h : ∀ j < m, ∀ w : Fin j → R,
      uProb (fun z : Ω × R => (∀ i, P z.1 (w i)) ∧ P z.1 z.2) ≤
        uProb (fun ω => ∀ i, P ω (w i)) * b) :
    uMean (fun ω => uProb (P ω) ^ m) ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j hj => h j (by omega))
    simp only [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hb)
    rw [← uMean_mul, uMean_probe_power P m (fun ω => uProb (P ω)),
      uMean_probe_power P m (fun _ => b)]
    apply uMean_mono
    intro w
    have hw := h m (Nat.lt_succ_self _) w
    rw [uProb_gate (fun ω => ∀ i, P ω (w i)) P] at hw
    rw [uProb_eq_uMean] at hw
    rw [← uMean_mul] at hw
    refine le_trans ?_ (le_trans hw ?_)
    · apply uMean_mono
      intro ω
      by_cases ha : ∀ i, P ω (w i) <;> simp [ha]
    · apply uMean_mono
      intro ω
      by_cases ha : ∀ i, P ω (w i) <;> simp [ha]

/-- Markov's inequality for the uniform finite distribution with a high moment. -/
theorem uProb_high_moment {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (m : ℕ) {b d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (h : uMean (fun ω => f ω ^ m) ≤ b ^ m) :
    uProb (fun ω => d * b < f ω) ≤ (d⁻¹) ^ m := by
  apply le_of_mul_le_mul_right _ (show 0 < (d * b) ^ m by positivity)
  have he : (d⁻¹) ^ m * (d * b) ^ m = b ^ m := by
    rw [← mul_pow, inv_mul_cancel_left₀ hd.ne']
  rw [he]
  refine le_trans ?_ h
  change uMean (fun ω => if d * b < f ω then 1 else 0) * _ ≤ _
  rw [← uMean_mul]
  apply uMean_mono
  intro ω
  by_cases hw : d * b < f ω
  · simpa [hw] using pow_le_pow_left₀ (mul_pos hd hb).le hw.le m
  · simpa [hw] using pow_nonneg (hf ω) m

theorem uProb_biUnion_le {ι : Type*} (s : Finset ι) (P : ι → Ω → Prop) :
    uProb (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, uProb (P i) := by
  unfold uProb
  rw [← Finset.sum_div, Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro ω _
  have hn : ∀ i ∈ s, (0 : ℝ) ≤ if P i ω then 1 else 0 := by
    intro i _
    split <;> simp
  split
  · rename_i h
    obtain ⟨i, hi, hω⟩ := h
    have hsingle := Finset.single_le_sum hn hi
    simpa only [ite_eq_left hω] using hsingle
  · exact Finset.sum_nonneg hn

/-- Split at the last bad level. No conditioning on being last is involved. -/
theorem uProb_last_le (E : Ω → Prop) (S : ℕ → Ω → Prop) (k : ℕ) :
    uProb E ≤ uProb (fun ω => E ω ∧ ∀ t < k, ¬ S t ω) +
      ∑ t ∈ range k, uProb (fun ω => E ω ∧ S t ω ∧
        ∀ u, t < u → u < k → ¬ S u ω) := by
  let P := fun t ω => E ω ∧ S t ω ∧ ∀ u, t < u → u < k → ¬ S u ω
  refine le_trans ?_ (add_le_add le_rfl (uProb_biUnion_le (range k) P))
  refine le_trans ?_ (uProb_union_le _ _)
  apply uProb_mono
  intro ω hE
  let Z := (range k).filter fun t => S t ω
  by_cases h : Z.Nonempty
  · obtain ⟨t, ht, hm⟩ := Z.exists_max_image id h
    obtain ⟨htk, hS⟩ := Finset.mem_filter.mp ht
    right
    refine ⟨t, htk, hE, hS, ?_⟩
    intro u hu huk hSu
    exact hu.not_ge (hm u (Finset.mem_filter.mpr ⟨mem_range.mpr huk, hSu⟩))
  · left
    exact ⟨hE, fun t ht hs => h ⟨t, Finset.mem_filter.mpr ⟨mem_range.mpr ht, hs⟩⟩⟩

theorem geom_probe_le {a β : ℝ} (ha : 0 ≤ a) (hab : a < β) (k : ℕ) :
    (∑ t ∈ range k, a ^ t * β ^ (k - 1 - t)) ≤ β ^ k / (β - a) := by
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  have h := geom_sum₂_mul a β k
  rw [← neg_sub a β, mul_neg, h, neg_sub]
  exact sub_le_self _ (pow_nonneg ha _)

/-- Price of repeated queries in the high-moment estimate. -/
def probeCoeff (A C a β : ℝ) : ℝ := A * (1 + C / (β - a))

theorem uProb_last_geom {E : Ω → Prop} (S : ℕ → Ω → Prop) (k : ℕ) {p A C a β : ℝ}
    (hp : 0 ≤ p) (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : 0 ≤ a) (hab : a < β)
    (h0 : uProb (fun ω => E ω ∧ ∀ t < k, ¬ S t ω) ≤ p * (A * β ^ k))
    (ht : ∀ t < k, uProb (fun ω => E ω ∧ S t ω ∧ ∀ u, t < u → u < k → ¬ S u ω)
      ≤ p * (C * a ^ t) * (A * β ^ (k - 1 - t))) :
    uProb E ≤ p * (probeCoeff A C a β * β ^ k) := by
  refine (uProb_last_le E S k).trans ?_
  calc
    _ ≤ p * (A * β ^ k) + (p * C * A) * ∑ t ∈ range k, a ^ t * β ^ (k - 1 - t) := by
      refine add_le_add h0 ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht'
      exact (ht t (mem_range.mp ht')).trans_eq (by ring)
    _ ≤ p * (A * β ^ k) + (p * C * A) * (β ^ k / (β - a)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (geom_probe_le ha hab k) (by positivity))
    _ = _ := by unfold probeCoeff; ring


theorem uProb_gate_le (E : Ω → Prop) (P : Ω → R → Prop) {b : ℝ}
    (h : ∀ ω, E ω → uProb (P ω) ≤ b) :
    uProb (fun z : Ω × R => E z.1 ∧ P z.1 z.2) ≤ uProb E * b := by
  rw [uProb_gate, uProb_eq_uMean, ← uMean_mul]
  apply uMean_mono
  intro ω
  by_cases hω : E ω
  · simpa [hω] using h ω hω
  · simp [hω]

theorem uProb_first [Nonempty R] (E : Ω → Prop) :
    uProb (fun z : Ω × R => E z.1) = uProb E := by
  rw [uProb_prod, uProb_eq_uMean]
  congr 1
  funext ω
  rw [uProb_eq_uMean]
  exact uMean_const (Ω := R) (if E ω then 1 else 0)

/-- Change of variables into a fresh experiment on an auxiliary finite space.
Only success needs to be carried into the comparison event. No conditioning on
absence of later collisions occurs in the comparison experiment. -/
theorem uProb_transport_le [Nonempty R] (E H : Ω → Prop)
    (P : Ω → R → Prop) (e : Ω × R ≃ Ω × R) {b : ℝ}
    (hmap : ∀ z, E z.1 → H (e z).1 ∧ P (e z).1 (e z).2)
    (hfresh : ∀ ω, H ω → uProb (P ω) ≤ b) :
    uProb E ≤ uProb H * b := by
  refine le_trans ?_ (uProb_gate_le H P hfresh)
  rw [← uProb_equiv e, ← uProb_first (R := R) E]
  exact uProb_mono hmap

/-- The next probe, with the previous ray inputs fixed. The event E selects
the forests left by the previous successes. One may also select any one
previous history and sum using `uProb_cond_fibers`. -/
structure ProbeStep (E : Ω → Prop) (P : Ω → R → Prop) (k : ℕ)
    (S : ℕ → Ω × R → Prop) (A C a β : ℝ) : Prop where
  stale : ∀ t < k, ∀ ω, E ω → uProb (fun r => S t (ω, r)) ≤ C * a ^ t
  clean : uProb (fun z : Ω × R => (E z.1 ∧ P z.1 z.2) ∧ ∀ t < k, ¬ S t z)
    ≤ uProb E * (A * β ^ k)
  suffix : ∀ t < k, uProb (fun z : Ω × R =>
      (E z.1 ∧ P z.1 z.2) ∧ S t z ∧ ∀ u, t < u → u < k → ¬ S u z) ≤
    uProb (fun z : Ω × R => E z.1 ∧ S t z) * (A * β ^ (k - 1 - t))

theorem ProbeStep.bound {E : Ω → Prop} {P : Ω → R → Prop} {k : ℕ}
    {S : ℕ → Ω × R → Prop} {A C a β : ℝ} (h : ProbeStep E P k S A C a β)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : 0 ≤ a) (hab : a < β) :
    uProb (fun z : Ω × R => E z.1 ∧ P z.1 z.2) ≤
      uProb E * (probeCoeff A C a β * β ^ k) := by
  apply uProb_last_geom S k (uProb_nonneg E) hA hC ha hab h.clean
  intro t ht
  refine (h.suffix t ht).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact uProb_gate_le E (fun ω r => S t (ω, r)) (h.stale t ht)
  · exact mul_nonneg hA (pow_nonneg (ha.trans hab.le) _)

/-- The high-moment uniform regularity estimate for one test. The previous
draws use the same forest as the new probe. -/
theorem uProb_probe_failure [Nonempty Ω] (P : Ω → R → Prop) (k m : ℕ)
    {d A C a β : ℝ} (hd : 0 < d) (hA : 0 < A) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hab : a < β)
    (h : ∀ j < m, ∀ w : Fin j → R, ∃ S,
      ProbeStep (fun ω => ∀ i, P ω (w i)) P k S A C a β) :
    uProb (fun ω => d * probeCoeff A C a β * β ^ k < uProb (P ω)) ≤ (d⁻¹) ^ m := by
  have hb : 0 < probeCoeff A C a β * β ^ k := by
    have hv : 0 < β := ha.trans_lt hab
    have hs : 0 < β - a := sub_pos.mpr hab
    unfold probeCoeff
    positivity
  rw [mul_assoc d]
  apply uProb_high_moment (fun ω => uProb_nonneg (P ω)) m hb hd
  apply uMean_moment_le P m _ hb.le
  intro j hj w
  obtain ⟨S, hs⟩ := h j hj w
  exact hs.bound hA.le hC ha hab


/-- Compare two events by an injection defined only on the source event. -/
theorem uProb_injOn (f : Ω → Ω) {E H : Ω → Prop} (hmap : ∀ x, E x → H (f x))
    (hinj : ∀ x y, E x → E y → f x = f y → x = y) : uProb E ≤ uProb H := by
  rw [uProb_card, uProb_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (univ.filter E).card ≤ (univ.filter H).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, hmap x (mem_filter.mp hx).2⟩
    · intro x hx y hy
      exact hinj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  exact_mod_cast hc

/-- A partial matching between actual and independent permutation addresses. -/
structure ProbeMatching (I J : Type*) where
  right : I → Option J
  left : J → Option I
  pair : ∀ i j, right i = some j ↔ left j = some i

namespace ProbeMatching

variable {I J V : Type*}

/-- Swap the values on each pair, leaving the unused coordinates unchanged. -/
def swap (M : ProbeMatching I J) (z : (I → V) × (J → V)) : (I → V) × (J → V) :=
  (fun i => match M.right i with
    | none => z.1 i
    | some j => z.2 j,
   fun j => match M.left j with
    | none => z.2 j
    | some i => z.1 i)

theorem involutive (M : ProbeMatching I J) : Function.Involutive (M.swap (V := V)) := by
  intro z
  apply Prod.ext
  · funext i
    cases h : M.right i with
    | none => simp [swap, h]
    | some j => simp [swap, h, (M.pair i j).mp h]
  · funext j
    cases h : M.left j with
    | none => simp [swap, h]
    | some i => simp [swap, h, (M.pair i j).mpr h]

def Agrees (M : ProbeMatching I J) (f : I → V) (g : J → V) : Prop :=
  ∀ i j, M.right i = some j → g j = f i

theorem agrees_swap (M : ProbeMatching I J) (z : (I → V) × (J → V)) :
    M.Agrees z.1 (M.swap z).2 := by
  intro i j h
  simp [swap, (M.pair i j).mp h]

theorem swap_unchanged (M : ProbeMatching I J) (z : (I → V) × (J → V))
    (i : I) (h : M.right i = none) : (M.swap z).1 i = z.1 i := by
  simp [swap, h]

end ProbeMatching

section Fresh

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [Nonempty V]

/-- A fresh comparison may choose its matching according to the trajectory.
The first field keeps the previous history unchanged. The second and third
say that replaying the matched answers in the fresh experiment succeeds and
determines the matched coordinates. All three are deterministic statements. -/
structure FreshReplay (E H : (I → V) → Prop) (P : (J → V) → Prop)
    (m : (I → V) → ProbeMatching I J) : Prop where
  past : ∀ f f', E f → (∀ i, (m f).right i = none → f' i = f i) → H f'
  replay : ∀ f g, E f → (m f).Agrees f g → P g
  recover : ∀ f f' g, E f → E f' → (m f).Agrees f g → (m f').Agrees f' g → m f = m f'

/-- A uniform finite change of variables for adaptive deferred decisions. -/
theorem FreshReplay.bound {E H : (I → V) → Prop} {P : (J → V) → Prop}
    {m : (I → V) → ProbeMatching I J} (h : FreshReplay E H P m)
    {b : ℝ} (hb : uProb P ≤ b) : uProb E ≤ uProb H * b := by
  let transfer (z : (I → V) × (J → V)) := (m z.1).swap z
  refine le_trans ?_ (uProb_gate_le H (fun _ => P) (fun _ _ => hb))
  rw [← uProb_first (R := J → V) E]
  apply uProb_injOn transfer
  · intro z hz
    exact ⟨h.past _ _ hz ((m z.1).swap_unchanged z),
      h.replay _ _ hz ((m z.1).agrees_swap z)⟩
  · intro z w hz hw he
    have hmatch : m z.1 = m w.1 := by
      apply h.recover z.1 w.1 (transfer z).2 hz hw ((m z.1).agrees_swap z)
      rw [he]
      exact (m w.1).agrees_swap w
    unfold transfer at he
    rw [hmatch] at he
    exact (m w.1).involutive.injective he

/-- Previous histories may use different comparison words and matchings.
The fresh return estimate is required only for the independent comparison. -/
theorem uProb_fresh_fibers (hist : (I → V) → T) (E H : (I → V) → Prop)
    (b : ℝ) (h : ∀ t, ∃ (P : (J → V) → Prop) (m : (I → V) → ProbeMatching I J),
      FreshReplay (fun f => hist f = t ∧ E f) (fun f => hist f = t ∧ H f) P m ∧
      uProb P ≤ b) : uProb E ≤ uProb H * b := by
  rw [← uProb_fibers hist E, ← uProb_fibers hist H, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  obtain ⟨P, m, hr, hb⟩ := h t
  exact hr.bound hb

end Fresh


theorem uProb_prod_bound (E H : Ω × R → Prop) (b : ℝ)
    (h : ∀ r, uProb (fun ω => E (ω,r)) ≤ uProb (fun ω => H (ω,r)) * b) :
    uProb E ≤ uProb H * b := by
  rw [← uProb_equiv (Equiv.prodComm R Ω) E, ← uProb_equiv (Equiv.prodComm R Ω) H,
    uProb_prod, uProb_prod, ← uMean_mul]
  exact uMean_mono h

section FreshRays

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [Nonempty V]

/-- Deferred decisions data for an arbitrary fixed ray. The independent
experiment may depend on the complete history of earlier queries. -/
def FreshWindow (J T : Type*) [Fintype J] [Fintype T] (E H : (I → V) × R → Prop)
    (b : ℝ) : Prop :=
  ∀ r : R, ∃ hist : (I → V) → T, ∀ t,
    ∃ (P : (J → V) → Prop) (m : (I → V) → ProbeMatching I J),
      FreshReplay (fun f => hist f = t ∧ E (f,r)) (fun f => hist f = t ∧ H (f,r)) P m ∧
      uProb P ≤ b

theorem FreshWindow.bound {E H : (I → V) × R → Prop} {b : ℝ}
    (h : FreshWindow J T E H b) : uProb E ≤ uProb H * b := by
  apply uProb_prod_bound
  intro r
  obtain ⟨hist, h⟩ := h r
  exact uProb_fresh_fibers hist _ _ b h

theorem ProbeStep.of_fresh [Nonempty R] (E : (I → V) → Prop) (P : (I → V) → R → Prop)
    (k : ℕ) (S : ℕ → (I → V) × R → Prop) (A C a β : ℝ)
    (hs : ∀ t < k, ∀ ω, E ω → uProb (fun r => S t (ω, r)) ≤ C * a ^ t)
    (hc : FreshWindow J T (fun z => (E z.1 ∧ P z.1 z.2) ∧ ∀ t < k, ¬ S t z)
      (fun z => E z.1) (A * β ^ k))
    (ht : ∀ t < k, FreshWindow J T
      (fun z => (E z.1 ∧ P z.1 z.2) ∧ S t z ∧ ∀ u, t < u → u < k → ¬ S u z)
      (fun z => E z.1 ∧ S t z) (A * β ^ (k - 1 - t))) :
    ProbeStep E P k S A C a β where
  stale := hs
  clean := by simpa only [uProb_first] using hc.bound
  suffix t h := (ht t h).bound

end FreshRays

end Caprace
