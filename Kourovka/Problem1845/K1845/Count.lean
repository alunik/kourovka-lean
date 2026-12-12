import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting the possible derived terms

On each sampled truncation, choose the least available shift and its
earliest occurrence. The short-interval hypothesis places the value at
that occurrence in the last F positions of the truncation. Sampling with
spacing F therefore yields distinct values.
-/

namespace K1845
namespace Count

private theorem repeat_sample {f : ℕ → ℕ} {s : ℕ}
    (hc : ∀ I : Finset ℕ, (∀ i ∈ I, 2 ≤ i) → (I.image f).card ≤ s)
    (A : ℕ → ℕ) (ha : ∀ j, 2 ≤ A j) :
    ∃ i j, i < j ∧ j ≤ s ∧ f (A i) = f (A j) := by
  have h := hc ((Finset.range (s+1)).image A) (by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    exact ha j)
  rw [Finset.image_image] at h
  have hlt : ((Finset.range (s+1)).image (f ∘ A)).card < (Finset.range (s+1)).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_image_lt hlt
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact ⟨i, j, h', by omega, heq⟩
  · exact ⟨j, i, h', by omega, heq.symm⟩

private theorem latest_value {f : ℕ → ℕ} {n p s a t : ℕ}
    (hf : Monotone f)
    (hb : ∀ i, 2 ≤ i → f i < n → 2*i+1 ≤ f i)
    (hshort : ∀ a r c t : ℕ, 2 ≤ a → a+s ≤ r → t < n → t < p →
      f r = 2*r+1+c → f r + c + a + s - 1 ≤ t →
      (∀ k, a ≤ k → f k ≤ t → 2*k+1+c ≤ f k) →
      (∀ k, a ≤ k → k < r → 2*k+1+c < f k) → False)
    (ha : 2 ≤ a) (hflat : f (a+s) = f a)
    (hl : f a ≤ t) (htn : t < n) (htp : t < p) :
    ∃ k, a ≤ k ∧ f k ≤ t ∧ t < f k + f a := by
  classical
  let P (c : ℕ) := ∃ k, a ≤ k ∧ f k ≤ t ∧ f k = 2*k+1+c
  have ex : ∃ c, P c := by
    have := hb a ha (hl.trans_lt htn)
    exact ⟨f a - (2*a+1), a, le_rfl, hl, by omega⟩
  let c := Nat.find ex
  have achieved : ∃ k, a ≤ k ∧ f k ≤ t ∧ f k = 2*k+1+c := Nat.find_spec ex
  let r := Nat.find achieved
  obtain ⟨har, hrt, heq⟩ : a ≤ r ∧ f r ≤ t ∧ f r = 2*r+1+c := Nat.find_spec achieved
  have min_shift (k : ℕ) (hak : a ≤ k) (hkt : f k ≤ t) : 2*k+1+c ≤ f k := by
    have hbk := hb k (ha.trans hak) (hkt.trans_lt htn)
    have hck : c ≤ f k - (2*k+1) :=
      Nat.find_min' ex (show P (f k - (2*k+1)) from ⟨k, hak, hkt, by omega⟩)
    omega
  have earliest (k : ℕ) (hak : a ≤ k) (hkr : k < r) : 2*k+1+c < f k := by
    have hkt := (hf hkr.le).trans hrt
    refine lt_of_le_of_ne (min_shift k hak hkt) ?_
    intro h
    exact hkr.not_ge (Nat.find_min' achieved ⟨hak, hkt, h.symm⟩)
  have hbound := min_shift (a+s) (by omega) (hflat.le.trans hl)
  have hfr := hf har
  have hsr : a+s ≤ r := by omega
  refine ⟨r, har, hrt, ?_⟩
  by_contra h
  exact hshort a r c t ha hsr htn htp heq (by omega) min_shift earliest

end Count

open Count in
theorem counting (f : ℕ → ℕ) (n p s : ℕ) (hf : Monotone f) (hs : 1 ≤ s)
    (hc : ∀ I : Finset ℕ, (∀ i ∈ I, 2 ≤ i) → (I.image f).card ≤ s)
    (hb : ∀ i, 2 ≤ i → f i < n → 2*i+1 ≤ f i)
    (hcap : ∀ i, f i ≤ n)
    (hjump : ∀ b, 2 ≤ b → f b < n → f b < f (b+p+1))
    (hshort : ∀ a r c t : ℕ, 2 ≤ a → a+s ≤ r → t < n → t < p →
      f r = 2*r+1+c → f r + c + a + s - 1 ≤ t →
      (∀ k, a ≤ k → f k ≤ t → 2*k+1+c ≤ f k) →
      (∀ k, a ≤ k → k < r → 2*k+1+c < f k) → False) :
    ∃ a, 2 ≤ a ∧ a ≤ (s+2)^2 ∧ (f a = n ∨ f ((s+2)^2 * f a) = n) := by
  obtain ⟨i, j, hij, hjs, heq⟩ := repeat_sample hc (fun i => 2+i*s) (fun _ => by omega)
  let a := 2+i*s
  have ha : 2 ≤ a := by unfold a; omega
  have ha' : a ≤ (s+2)^2 := by
    have := Nat.mul_le_mul_right s (show i ≤ s by omega)
    unfold a
    nlinarith
  refine ⟨a, ha, ha', ?_⟩
  by_cases hstop : f a = n
  · exact Or.inl hstop
  right
  have hfa : f a < n := lt_of_le_of_ne (hcap a) hstop
  have hflat : f (a+s) = f a := by
    apply le_antisymm _ (hf (Nat.le_add_right _ _))
    have he : f a = f (2+j*s) := heq
    apply le_trans _ he.ge
    apply hf
    have hm := Nat.mul_le_mul_right s hij
    rw [Nat.succ_mul] at hm
    unfold a
    omega
  have hF := hb (a+s) (by omega) (hflat.le.trans_lt hfa)
  rw [hflat] at hF
  let D := (s+2)^2 * f a
  by_contra hbad
  have hd : f D < n := lt_of_le_of_ne (hcap D) hbad
  have hsmall : (s+1)*f a ≤ D :=
    Nat.mul_le_mul_right (f a) (by nlinarith : s+1 ≤ (s+2)^2)
  have hlb : f a ≤ (s+1)*f a := by
    rw [Nat.succ_mul]
    omega
  have hd' := hb D (by omega) hd
  have htn : (s+1)*f a < n := by omega
  have hp : p ≤ (s+1)*f a := by
    by_contra hlarge
    have sample (j : ℕ) :
        ∃ k, 2 ≤ k ∧ (j ≤ s → j * f a < f k ∧ f k ≤ (j+1)*f a) := by
      by_cases hj : j ≤ s
      · have hle := Nat.mul_le_mul_right (f a) (Nat.succ_le_succ hj)
        have hlow : f a ≤ (j+1)*f a := by rw [Nat.succ_mul]; omega
        obtain ⟨k, hak, hku, hkl⟩ := latest_value hf hb hshort ha hflat hlow
          (hle.trans_lt htn) (hle.trans_lt (lt_of_not_ge hlarge))
        rw [Nat.succ_mul] at hkl
        exact ⟨k, ha.trans hak, fun _ => ⟨by omega, hku⟩⟩
      · exact ⟨2, le_rfl, fun h => (hj h).elim⟩
    let A (j : ℕ) := Classical.choose (sample j)
    have spec (j : ℕ) : 2 ≤ A j ∧ (j ≤ s → j * f a < f (A j) ∧ f (A j) ≤ (j+1)*f a) :=
      Classical.choose_spec (sample j)
    obtain ⟨u, v, huv, hvs, hval⟩ := repeat_sample hc A (fun j => (spec j).1)
    have hu := ((spec u).2 (by omega)).2
    have hv := ((spec v).2 hvs).1
    have hsep : (u+1)*f a ≤ v*f a := Nat.mul_le_mul_right (f a) huv
    exact ((hu.trans hsep).trans_lt hv).ne hval
  have hlong : 2+s*(p+1) ≤ D := by
    have hp' := Nat.mul_le_mul_left s hp
    have h2 := Nat.mul_le_mul_left (s+2) (show 1 ≤ f a by omega)
    unfold D
    nlinarith [Nat.zero_le (s * f a)]
  obtain ⟨u, v, huv, hvs, hval⟩ :=
    repeat_sample hc (fun k => 2+k*(p+1)) (fun _ => by omega)
  have hsep := Nat.mul_le_mul_right (p+1) huv
  rw [Nat.succ_mul] at hsep
  have hlim := Nat.mul_le_mul_right (p+1) hvs
  have hu : f (2+u*(p+1)) < n := (hf (by omega : 2+u*(p+1) ≤ D)).trans_lt hd
  have hstep := hjump (2+u*(p+1)) (by omega) hu
  have hlast := hf (by omega : 2+u*(p+1)+p+1 ≤ 2+v*(p+1))
  exact (hstep.trans_le hlast).ne hval

end K1845
