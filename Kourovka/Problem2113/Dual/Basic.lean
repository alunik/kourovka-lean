import Mathlib

/-!
The subgroup suggested by Bergman, with the 2-adic topology on ℤ.
We describe membership by congruences. The limits are ordinary integers.
-/

noncomputable section
open Filter Set
namespace MaxDual

def Approaches (U : Ultrafilter ℕ) (f : ℕ → ℤ) (z : ℤ) : Prop :=
  ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), (2 : ℤ)^k ∣ f i - z

theorem vanishes (z : ℤ) (hz : ∀ k : ℕ, (2 : ℤ)^k ∣ z) : z = 0 := by
  by_contra ne
  have ub := Int.natAbs_le_of_dvd_ne_zero (hz z.natAbs) ne
  exact (Nat.not_le_of_lt (Nat.lt_two_pow_self (n := z.natAbs)))
    (by simpa [Int.natAbs_pow] using ub)

theorem Approaches.unique {U : Ultrafilter ℕ} {f : ℕ → ℤ} {x y : ℤ}
    (hx : Approaches U f x) (hy : Approaches U f y) : x = y := by
  apply sub_eq_zero.mp
  apply vanishes
  intro k
  obtain ⟨i, hi, hj⟩ := ((hx k).and (hy k)).exists
  simpa only [sub_sub_sub_cancel_left] using dvd_sub hj hi

theorem Approaches.add {U : Ultrafilter ℕ} {f g : ℕ → ℤ} {x y : ℤ}
    (hx : Approaches U f x) (hy : Approaches U g y) : Approaches U (f+g) (x+y) := by
  intro k
  filter_upwards [hx k, hy k] with i hi hj
  rw [Pi.add_apply, add_sub_add_comm]
  exact dvd_add hi hj

def G : AddSubgroup (ℕ → ℤ) where
  carrier := {f | ∀ U : Ultrafilter ℕ, ∃ z : ℤ, Approaches U f z}
  zero_mem' := fun _ => ⟨0, fun _ => Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    intro f g hf hg U
    obtain ⟨x,hx⟩ := hf U
    obtain ⟨y,hy⟩ := hg U
    exact ⟨x+y,hx.add hy⟩
  neg_mem' := by
    intro f hf U
    obtain ⟨x,hx⟩ := hf U
    refine ⟨-x, fun k => ?_⟩
    filter_upwards [hx k] with i hi
    rw [Pi.neg_apply, neg_sub_neg, ← neg_sub]
    exact dvd_neg.mpr hi

theorem limit_exists (U : Ultrafilter ℕ) (f : G) : ∃ z, Approaches U f.val z :=
  f.property U

def ev (U : Ultrafilter ℕ) : G →+ ℤ where
  toFun f := (limit_exists U f).choose
  map_zero' := (limit_exists U 0).choose_spec.unique (fun _ => Eventually.of_forall fun _ => by simp)
  map_add' f g := (limit_exists U (f+g)).choose_spec.unique
    ((limit_exists U f).choose_spec.add (limit_exists U g).choose_spec)

theorem ev_spec (U : Ultrafilter ℕ) (f : G) : Approaches U f.val (ev U f) :=
  (limit_exists U f).choose_spec

theorem map_dvd (h : G →+ ℤ) (f : G) (k : ℕ) (hf : ∀ i, (2 : ℤ)^k ∣ f.val i) :
    (2 : ℤ)^k ∣ h f := by
  choose q hq using hf
  have mem : q ∈ G := by
    intro U
    obtain ⟨i, hi⟩ := (ev_spec U f k).exists
    have dv : (2 : ℤ)^k ∣ ev U f := by
      simpa using dvd_sub (show (2 : ℤ)^k ∣ f.val i from ⟨q i, hq i⟩) hi
    obtain ⟨w, hw⟩ := dv
    refine ⟨w, fun j => ?_⟩
    filter_upwards [ev_spec U f (k+j)] with t ht
    rw [hq t, hw, ← mul_sub, pow_add] at ht
    exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ)^k ≠ 0)).mp ht
  have eq : f = ((2 : ℤ)^k) • (⟨q,mem⟩ : G) := by
    apply Subtype.ext
    funext i
    exact hq i
  refine ⟨h ⟨q,mem⟩, ?_⟩
  simp [eq, map_zsmul]

def cut (A : Set ℕ) : G →+ G where
  toFun f := ⟨A.indicator f.val, by
    intro U
    rcases U.mem_or_compl_mem A with ha|ha
    · refine ⟨ev U f, fun k => ?_⟩
      filter_upwards [show A ∈ (U : Filter ℕ) from ha, ev_spec U f k] with i hi hfi
      rwa [Set.indicator_of_mem hi]
    · refine ⟨0, fun k => ?_⟩
      filter_upwards [show Aᶜ ∈ (U : Filter ℕ) from ha] with i hi
      simp [Set.indicator_of_notMem (show i ∉ A from hi)]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    change A.indicator (fun _ => (0 : ℤ)) i = 0
    simp
  map_add' f g := by
    apply Subtype.ext
    exact Set.indicator_add A f.val g.val

theorem cut_val (A : Set ℕ) (f : G) : (cut A f).val = A.indicator f.val := rfl

def constOne : G :=
  ⟨fun _ => 1, fun _ => ⟨1, fun _ => Eventually.of_forall fun _ => by simp⟩⟩

def unitOn (A : Set ℕ) : G := cut A constOne

theorem ev_unitOn (U : Ultrafilter ℕ) (A : Set ℕ) [Decidable (A ∈ U)] :
    ev U (unitOn A) = if A ∈ U then 1 else 0 := by
  apply (ev_spec U _).unique
  intro k
  split_ifs with h
  · filter_upwards [show A ∈ (U : Filter ℕ) from h] with i hi
    simp [unitOn, cut_val, hi, constOne]
  · have ha : Aᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr h
    filter_upwards [show Aᶜ ∈ (U : Filter ℕ) from ha] with i hi
    simp [unitOn, cut_val, show i ∉ A from hi]

end MaxDual
