import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Charging seed penalties to horizontal positions

Every horizontal position lies below a chain of seeds. If one seed is strictly
below another of height j, the latter has a second tallest child, disjoint from
the first seed. This child has at least j horizontal positions. Along one
chain the sizes therefore grow at least quadratically in the rank.

A seed of size B spreads its charge evenly over its B positions. A fourth-power
bound on the charge gives a telescoping bound along each chain. This avoids
grouping the sizes in dyadic classes.
-/

noncomputable section
namespace Caprace

open scoped BigOperators Classical
open Filter Finset

/-- The chain penalty in the weighted sum. -/
def penalty (L γ : ℝ) (h : ℕ) : ℝ := min L (h * Real.log (1 / γ))

/-- An upper bound for the logarithmic prefactor of a seed of size B. -/
def seedCap (C : ℝ) (d B : ℕ) : ℝ :=
  C * Real.log (2 * d) * Real.log (2 * B) ^ 3

private theorem charge_step_real {P B r s : ℝ}
    (hp : 0 ≤ P) (hb : 0 < B) (hr : 1 ≤ r) (hs : 0 < s)
    (hstep : s^2 = r^2 + 1) (hrb : r^4 ≤ 4*B) (hpb : P^4 ≤ B) :
    P / B ≤ 24 / r - 24 / s := by
  have hr₀ : 0 < r := by linarith
  have hs₂ : s ≤ 2*r := by nlinarith
  have hpr : P * r^3 ≤ 4 * B := by
    rcases le_total P r with h | h
    · calc
        _ ≤ r * r^3 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = r^4 := by ring
        _ ≤ _ := hrb
    · calc
        _ ≤ P * P^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le h 3) hp
        _ = P^4 := by ring
        _ ≤ _ := by linarith
  have hrs : r*s*(r+s) ≤ 6*r^3 := by
    calc
      _ ≤ r * (2*r) * (r+2*r) := by gcongr
      _ = _ := by ring
  have he : 24 / r - 24 / s = 24 / (r*s*(r+s)) := by
    field_simp
    nlinarith
  rw [he]
  apply (div_le_div_iff₀ hb (by positivity)).2
  calc
    _ ≤ P * (6*r^3) := mul_le_mul_of_nonneg_left hrs hp
    _ ≤ _ := by linarith

private theorem charge_step {m n B : ℕ} {P : ℝ} (hm : 1 ≤ m)
    (hb : 2*m^2+n^2 ≤ 2*B) (hp : 0 ≤ P) (hpb : P^4 ≤ B) :
    P / B ≤ 24 / Real.sqrt (m+n : ℝ) - 24 / Real.sqrt (m+(n+1 : ℕ) : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb' : (2 : ℝ)*m^2+n^2 ≤ 2*B := by exact_mod_cast hb
  have hr : (1 : ℝ) ≤ Real.sqrt (m+n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine charge_step_real hp ?_ hr (by positivity) ?_ ?_ hpb
  · nlinarith [sq_nonneg (n : ℝ)]
  · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    ring
  · rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ((m : ℝ) - n), sq_nonneg (m : ℝ)]

/-- Pairwise growth of seeds along a chain, as read from their heights. -/
def SeedStep {ι : Type*} (B j : ι → ℕ) (i l : ι) : Prop :=
  j i < j l ∧ B i + j l ≤ B l

/-- Sum of the shares paid by a single horizontal position. -/
theorem sum_chain_share {ι : Type*}
    (T : Finset ι) (B j : ι → ℕ) (P : ι → ℝ)
    {m n : ℕ} (hm : 1 ≤ m)
    (hsep : ∀ i ∈ T, ∀ l ∈ T, i ≠ l → SeedStep B j i l ∨ SeedStep B j l i)
    (hh : ∀ i ∈ T, n ≤ j i)
    (hg : ∀ i ∈ T, 2*m^2+n^2 ≤ 2*B i)
    (hp : ∀ i ∈ T, 0 ≤ P i)
    (hb : ∀ i ∈ T, (P i)^4 ≤ B i) :
    ∑ i ∈ T, P i / B i ≤ 24 / Real.sqrt (m+n : ℝ) := by
  induction T using Finset.strongInductionOn generalizing n with
  | _ T ih =>
    by_cases he : T.Nonempty
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image T j he
      have hi' := hh i hi
      have hl : ∀ l ∈ T.erase i, SeedStep B j i l := by
        intro l h
        obtain ⟨hne, hl⟩ := Finset.mem_erase.mp h
        exact (hsep i hi l hl (Ne.symm hne)).resolve_right
          (fun hs => (Nat.not_lt_of_ge (hmin l hl)) hs.1)
      have hnext : ∀ l ∈ T.erase i, n+1 ≤ j l := by
        intro l h
        exact Nat.lt_of_le_of_lt hi' (hl l h).1
      have hsize : ∀ l ∈ T.erase i, 2*m^2+(n+1)^2 ≤ 2*B l := by
        intro l h
        nlinarith [(hl l h).2, hnext l h, hg i hi]
      have hr := ih (T.erase i) (Finset.erase_ssubset hi)
        (n := n+1)
        (fun u hu v hv => hsep u (Finset.mem_of_mem_erase hu)
          v (Finset.mem_of_mem_erase hv)) hnext hsize
        (fun u hu => hp u (Finset.mem_of_mem_erase hu))
        (fun u hu => hb u (Finset.mem_of_mem_erase hu))
      have hs := charge_step hm (hg i hi) (hp i hi) (hb i hi)
      rw [← Finset.add_sum_erase T _ hi]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
      positivity

/-- The data required of the horizontal positions below each seed.
A strict ancestor tied at height j adds a disjoint tallest child of height
j−1. The proper-subtree inequality supplies at least 2(j−1)+1 ≥ j positions.
No information about the lengths of the continuation chains is needed. -/
structure SeedLayout {α ι : Type*} (d : ℕ) (U : Finset α) (T : Finset ι)
    (S : ι → Finset α) (j : ι → ℕ) : Prop where
  subset : ∀ i ∈ T, S i ⊆ U
  min_size : ∀ i ∈ T, d ≤ (S i).card
  shared : ∀ i ∈ T, ∀ l ∈ T, i ≠ l → ∀ a, a ∈ S i → a ∈ S l →
    SeedStep (fun k => (S k).card) j i l ∨ SeedStep (fun k => (S k).card) j l i

/-- The cost of all seeds, counted once for each seed. -/
theorem sum_seed_charges {α ι : Type*} {d m : ℕ}
    {U : Finset α} {T : Finset ι} {S : ι → Finset α} {j : ι → ℕ}
    (hl : SeedLayout d U T S j) (hm : 1 ≤ m) (hd : m^2 ≤ d)
    (P : ι → ℝ) (hp : ∀ i ∈ T, 0 ≤ P i)
    (hb : ∀ i ∈ T, (P i)^4 ≤ (S i).card) :
    ∑ i ∈ T, P i ≤ U.card * (24 / Real.sqrt m) := by
  let B := fun i => (S i).card
  have hg : ∀ i ∈ T, m^2 ≤ B i := fun i hi => hd.trans (hl.min_size i hi)
  have hshare (i : ι) (hi : i ∈ T) :
      P i = ∑ a ∈ U, if a ∈ S i then P i / B i else 0 := by
    have hf : U.filter (fun a => a ∈ S i) = S i := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun ha => ⟨hl.subset i hi ha, ha⟩⟩
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]
    have hpos : 0 < B i := lt_of_lt_of_le (by positivity) (hg i hi)
    have hn : (B i : ℝ) ≠ 0 := by positivity
    change P i = (B i : ℝ) * (P i / B i)
    field_simp
  calc
    _ = ∑ i ∈ T, ∑ a ∈ U, if a ∈ S i then P i / B i else 0 :=
      Finset.sum_congr rfl hshare
    _ = ∑ a ∈ U, ∑ i ∈ T, if a ∈ S i then P i / B i else 0 := Finset.sum_comm
    _ ≤ ∑ _a ∈ U, 24 / Real.sqrt m := by
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.sum_filter]
      let R := T.filter (fun i => a ∈ S i)
      have hmemb (i : ι) (hi : i ∈ R) : i ∈ T ∧ a ∈ S i :=
        Finset.mem_filter.mp hi
      have hs : ∀ i ∈ R, ∀ l ∈ R, i ≠ l → SeedStep B j i l ∨ SeedStep B j l i :=
        fun i hi l hh ne => hl.shared i (hmemb i hi).1 l (hmemb l hh).1 ne a
          (hmemb i hi).2 (hmemb l hh).2
      have hg' : ∀ i ∈ R, 2*m^2+0^2 ≤ 2*B i := by
        intro i hi
        simpa using Nat.mul_le_mul_left 2 (hg i (hmemb i hi).1)
      simpa using sum_chain_share R B j P (n := 0) hm hs
        (fun _ _ => Nat.zero_le _) hg'
        (fun i hi => hp i (hmemb i hi).1) (fun i hi => hb i (hmemb i hi).1)
    _ = _ := by simp

theorem seedCap_nonneg {C : ℝ} {d B : ℕ} (hC : 0 ≤ C) (hd : 1 ≤ d) (hB : d ≤ B) :
    0 ≤ seedCap C d B := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB' : (d : ℝ) ≤ B := by exact_mod_cast hB
  have h₁ : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  unfold seedCap
  positivity

/-- The logarithm raised to the sixteenth power grows sublinearly. Taking the
threshold in d makes the resulting fourth-power bound simultaneous for all B ≥ d. -/
theorem eventually_seedCap_fourth (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, ∀ B : ℕ, d ≤ B →
      0 ≤ seedCap C d B ∧ (seedCap C d B)^4 ≤ B := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := 16)).def
      (show 0 < 1 / (2 * (C^4+1)) by positivity))
  obtain ⟨D, hD⟩ := exists_nat_gt X
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop 1] with d hd h₁
  intro B hB
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast h₁
  have hD' : (D : ℝ) ≤ d := by exact_mod_cast hd
  have hB' : (d : ℝ) ≤ B := by exact_mod_cast hB
  have hl : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 * d) ≤ Real.log (2 * B) :=
    Real.log_le_log (by linarith) (by linarith)
  have he := hX (2 * B) (by linarith)
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log (2*B)^16 by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ 2*B by positivity)] at he
  have hf : Real.log (2*B)^16 * (2*(C^4+1)) ≤ 2*B := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(C^4+1))).mp
    simpa [div_eq_mul_inv, mul_comm] using he
  have hn := seedCap_nonneg hC h₁ hB
  refine ⟨hn, ?_⟩
  calc
    _ ≤ (C * Real.log (2*B) * Real.log (2*B)^3)^4 := by
      apply pow_le_pow_left₀ hn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC) (by positivity)
    _ = C^4 * Real.log (2*B)^16 := by ring
    _ ≤ _ := by linarith [show 0 ≤ Real.log (2*B)^16 by positivity]

/-- The seed charges are uniformly little-o of the total number of positions.
The threshold depends only on C and ε. In particular it is uniform over the
finite index types, the sets, the chain lengths, and their arrangement. -/
theorem eventually_sum_seed_charges (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {α ι : Type*} {U : Finset α} {T : Finset ι}
      {S : ι → Finset α} {j : ι → ℕ}, SeedLayout d U T S j →
      ∀ P : ι → ℝ, (∀ i ∈ T, P i ≤ seedCap C d (S i).card) →
      ∑ i ∈ T, P i ≤ U.card * ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((24 / ε)^2)
  have hm₀ : (0 : ℝ) < m := lt_of_le_of_lt (sq_nonneg _) hm
  have hm₁ : 1 ≤ m := by exact_mod_cast hm₀
  have hratio : 24 / Real.sqrt m ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hε]
    exact (Real.le_sqrt (by positivity) hm₀.le).2 hm.le
  filter_upwards [eventually_seedCap_fourth C hC, eventually_ge_atTop (m^2)] with d hd hdm
  intro α ι U T S j hl P hp
  calc
    _ ≤ ∑ i ∈ T, seedCap C d (S i).card := Finset.sum_le_sum hp
    _ ≤ U.card * (24 / Real.sqrt m) := sum_seed_charges hl hm₁ hdm _
      (fun i hi => (hd _ (hl.min_size i hi)).1)
      (fun i hi => (hd _ (hl.min_size i hi)).2)
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)

/-- Specialization to the penalty assigned to each continuation chain. -/
theorem eventually_sum_penalty (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {α ι : Type*} {U : Finset α} {T : Finset ι}
      {S : ι → Finset α} {j : ι → ℕ}, SeedLayout d U T S j →
      ∀ (γ : ℝ) (h : ι → ℕ),
      ∑ i ∈ T, penalty (seedCap C d (S i).card) γ (h i) ≤ U.card * ε := by
  filter_upwards [eventually_sum_seed_charges C ε hC hε] with d hd
  intro α ι U T S j hl γ h
  exact hd hl _ (fun _ _ => min_le_left _ _)

end Caprace

