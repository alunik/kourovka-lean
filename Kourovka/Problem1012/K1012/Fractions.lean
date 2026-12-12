import Mathlib

/-! Ore's intersection property from the positive growth estimate. -/
noncomputable section
open scoped Classical Pointwise
namespace K1012

variable {G : Type} [Group G] (A : Finset G)
private theorem in_power {x : G} (hx : x ∈ Submonoid.closure (A : Set G)) :
    ∃ n : ℕ, x ∈ A ^ n := by
  induction hx using Submonoid.closure_induction with
  | mem x h => exact ⟨1, by rw [pow_one]; exact h⟩
  | one => exact ⟨0, by simp⟩
  | mul x y _ _ ih jh =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := jh
    exact ⟨i+j,by rw [pow_add]; exact Finset.mul_mem_mul hi hj⟩

private theorem from_power (n : ℕ) {x : G} (hx : x ∈ A^n) :
    x ∈ Submonoid.closure (A : Set G) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Finset.mem_one] at hx
    exact hx.symm ▸ (Submonoid.closure (A : Set G)).one_mem
  | succ n ih =>
    rw [pow_succ, Finset.mem_mul] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    exact (Submonoid.closure (A : Set G)).mul_mem (ih ha) (Submonoid.subset_closure hb)

private theorem ore (h1 : 1 ∈ A)
    (hu : ∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ n : ℕ, (A^n).card^k ≤ 2^(2*n+C))
    (a b : G) (ha : a ∈ Submonoid.closure (A : Set G))
    (hb : b ∈ Submonoid.closure (A : Set G)) :
    ∃ x ∈ Submonoid.closure (A : Set G), ∃ y ∈ Submonoid.closure (A : Set G), x*a = y*b := by
  obtain ⟨i,hi⟩ := in_power A ha
  obtain ⟨j,hj⟩ := in_power A hb
  let m := i+j
  have ham : a ∈ A^m := Finset.pow_subset_pow_right h1 (Nat.le_add_right i j) hi
  have hbm : b ∈ A^m := Finset.pow_subset_pow_right h1 (Nat.le_add_left j i) hj
  by_contra hn
  have more (n : ℕ) : (A^n).card + (A^n).card ≤ (A^(n+m)).card := by
    have hd : Disjoint (A^n * {a}) (A^n * {b}) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨u,hu',x,hx,rfl⟩ := Finset.mem_mul.mp hz
      obtain ⟨v,hv,y,hy,he⟩ := Finset.mem_mul.mp hz'
      obtain rfl := Finset.mem_singleton.mp hx
      obtain rfl := Finset.mem_singleton.mp hy
      exact hn ⟨u,from_power A n hu',v,from_power A n hv,he.symm⟩
    have hs : A^n * {a} ∪ A^n * {b} ⊆ A^(n+m) := by
      rw [pow_add]
      exact Finset.union_subset
        (Finset.mul_subset_mul (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr ham))
        (Finset.mul_subset_mul (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hbm))
    simpa only [Finset.card_union_of_disjoint hd, Finset.card_mul_singleton] using
      (Finset.card_le_card hs)
  have grow (r : ℕ) : 2^r ≤ (A^(m*r)).card := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,Nat.mul_succ m r,mul_two]
      exact (Nat.add_le_add ih ih).trans (more _)
  obtain ⟨C,hC⟩ := hu (2*m+1) (by omega)
  have he := (Nat.pow_le_pow_left (grow (C+1)) (2*m+1)).trans (hC _)
  rw [← pow_mul] at he
  exact (Nat.not_lt_of_le he) (Nat.pow_lt_pow_right (by decide) (by nlinarith))

theorem fractions (h1 : 1 ∈ A)
    (hu : ∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ n : ℕ, (A^n).card^k ≤ 2^(2*n+C)) :
    ∀ g ∈ Subgroup.closure (A : Set G), ∃ a ∈ Submonoid.closure (A : Set G),
      ∃ b ∈ Submonoid.closure (A : Set G), g = a⁻¹ * b := by
  let S := Submonoid.closure (A : Set G)
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g h => exact ⟨1,S.one_mem,g,Submonoid.subset_closure h,by simp⟩
  | one => exact ⟨1,S.one_mem,1,S.one_mem,by simp⟩
  | inv g _ ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    exact ⟨b,hb,a,ha,by simp⟩
  | mul g h _ _ ih jh =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    obtain ⟨c,hc,d,hd,rfl⟩ := jh
    obtain ⟨u,hu',v,hv,he⟩ := ore A h1 hu b c hb hc
    refine ⟨u*a,S.mul_mem hu' ha,v*d,S.mul_mem hv hd,?_⟩
    have hb' : b = u⁻¹*(v*c) := by rw [← he, inv_mul_cancel_left]
    rw [hb']
    group

end K1012
