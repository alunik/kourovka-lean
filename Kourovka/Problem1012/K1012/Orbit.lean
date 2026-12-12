import K1012.Base

noncomputable section
open scoped Classical Pointwise
namespace K1012
namespace Orbit

def H (A : Tower) (i : ℕ) : Perm := A.R i 1 * A.D i 1 (-1) 0

variable (A : Tower)

lemma advance (i : ℕ) (j : Dig A.s i) (z : X) :
    H A i (A.pack i (j,z)) = A.pack i (j+1,
      if j = 0 then A.D (i+1) 1 (-1) 0 z else
      if j = 1 then A.R (i+1) 1 z else z) := by
  unfold H
  rw [Equiv.Perm.mul_apply, A.dact, A.ract, A.good]

/-- Starting at the zero digit, after n steps the tail has taken m full steps.
The directed part of one further step is pending exactly at digit 1. -/
lemma iterate (i n : ℕ) (z : X) :
    ∃ m : ℕ, m ≤ n ∧ (0 < n → m < n) ∧ (1 < n → 0 < m) ∧
      (H A i ^ n) (A.pack i (0,z)) =
        A.pack i ((n : Dig A.s i),
          if (n : Dig A.s i) = 1 then
            A.D (i+1) 1 (-1) 0 ((H A (i+1) ^ m) z)
          else (H A (i+1) ^ m) z) := by
  have : Fact (1 < A.s i + 2) := ⟨by omega⟩
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm', hm, hp, he⟩ := ih
    by_cases h1 : (n : Dig A.s i) = 1
    · have hn : n ≠ 0 := by
        rintro rfl
        simp at h1
      refine ⟨m+1, by omega, by omega, by omega, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, he, advance, Nat.cast_succ, h1]
      simp [pow_succ', H, Equiv.Perm.mul_apply]
    · have hn : n ≠ 1 := by
        rintro rfl
        simp at h1
      refine ⟨m, by omega, by omega, by omega, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, he, advance, Nat.cast_succ]
      simp [h1]

/-- No positive iterate can carry either point over zero to either such point. -/
lemma noReturn (i n : ℕ) (e f : Bit) (hn : 0 < n) :
    (H A i ^ n) (0,e) ≠ (0,f) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    intro h
    have : Fact (1 < A.s i + 2) := ⟨by omega⟩
    obtain ⟨m, _, hm, hp, he⟩ := iterate A i n (0,e)
    rw [A.home, h] at he
    have hq := (A.pack i).injective ((A.home i f).trans he)
    have h0 : (n : Dig A.s i) = 0 := (congrArg Prod.fst hq).symm
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at h0
    apply ih m (hm hn) (i+1) (hp (by omega))
    simpa [h0] using (congrArg Prod.snd hq).symm

def shift (b : Bool) : Perm :=
  H A 0 * (if b then A.D 0 0 0 1 else 1)

def encode : (n : ℕ) → (Fin n → Bool) → Perm
  | 0, _ => 1
  | n+1, f => encode n (fun j => f j.succ) * shift A (f 0)

lemma away (b : Bool) (m : ℕ) (e : Bit) (hm : 0 < m) :
    shift A b ((H A 0 ^ m) (0,e)) = (H A 0 ^ (m+1)) (0,e) := by
  have h : ((H A 0 ^ m) (0,e)).1 ≠ 0 := by
    intro h0
    exact noReturn A 0 m e ((H A 0 ^ m) (0,e)).2 hm (Prod.ext h0 rfl)
  cases b <;> simp [shift, pow_succ', Equiv.Perm.mul_apply, A.lamp, h]

lemma tail (n : ℕ) (f : Fin n → Bool) (m : ℕ) (e : Bit) (hm : 0 < m) :
    encode A n f ((H A 0 ^ m) (0,e)) = (H A 0 ^ (n+m)) (0,e) := by
  induction n generalizing m with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode, Equiv.Perm.mul_apply, away A _ _ _ hm, ih _ _ (by omega)]
    rw [show n + (m+1) = n+1+m by omega]

lemma read (n : ℕ) (f : Fin (n+1) → Bool) :
    encode A (n+1) f (0,0) = (H A 0 ^ (n+1)) (0, if f 0 then 1 else 0) := by
  have hz : shift A (f 0) (0,0) =
      (H A 0 ^ 1) (0, if f 0 then 1 else 0) := by
    cases f 0 <;> simp [shift, A.lamp]
  rw [encode, Equiv.Perm.mul_apply, hz, tail A n _ 1 _ (by omega)]

lemma injective (n : ℕ) : Function.Injective (encode A n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro f g h
    have hx := congrArg (fun p : Perm => p (0,0)) h
    rw [read, read] at hx
    have hb := congrArg Prod.snd ((H A 0 ^ (n+1)).injective hx)
    have hh : f 0 = g 0 := by
      cases hf : f 0 <;> cases hg : g 0 <;> simp [hf,hg] at hb ⊢
    rw [encode, encode, hh] at h
    have ht := ih (mul_right_cancel h)
    funext j
    exact Fin.cases hh (fun k => congrFun ht k) j

private lemma mem_four (S : Finset Perm) {a b c d : Perm} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) : a * (b * c) * d ∈ S ^ 4 := by
  rw [← mul_assoc, pow_succ S 3, pow_succ S 2, pow_two]
  exact Finset.mem_mul.mpr ⟨_, Finset.mem_mul.mpr
    ⟨_, Finset.mem_mul.mpr ⟨_, ha, _, hb, rfl⟩, _, hc, rfl⟩, _, hd, rfl⟩

lemma shift_mem (b : Bool) :
    shift A b ∈ (alphabet A ∪ (alphabet A)⁻¹) ^ 4 := by
  have hd : A.D 0 1 (-1) 0 = A.D 0 1 0 0 * (A.D 0 0 1 0)⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    simpa using (A.dadd 0 1 (-1) 0 0 1 0).symm
  rw [shift, H, hd]
  apply mem_four
  · apply Finset.mem_union_left
    simp [alphabet]
  · apply Finset.mem_union_left
    simp [alphabet]
  · apply Finset.mem_union_right
    exact Finset.mem_inv.mpr ⟨A.D 0 0 1 0, by simp [alphabet], rfl⟩
  · apply Finset.mem_union_left
    cases b <;> simp [alphabet]

lemma encode_mem (n : ℕ) (f : Fin n → Bool) :
    encode A n f ∈ (alphabet A ∪ (alphabet A)⁻¹) ^ (4*n) := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode, Nat.mul_succ, pow_add]
    exact Finset.mem_mul.mpr ⟨_, ih _, _, shift_mem A _, rfl⟩

end Orbit

theorem lower (A : Tower) (n : ℕ) :
    2^n ≤ (((alphabet A ∪ (alphabet A)⁻¹) ^ (4*n)) : Finset Perm).card := by
  calc
    2^n = (Finset.univ : Finset (Fin n → Bool)).card := by simp
    _ = (Finset.univ.image (Orbit.encode A n)).card :=
      (Finset.card_image_of_injective _ (Orbit.injective A n)).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro g hg
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hg
      exact Orbit.encode_mem A n f

end K1012
