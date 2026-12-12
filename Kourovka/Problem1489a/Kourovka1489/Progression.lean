import Kourovka1489.GapPosition

/-! # From a sorted list of free doubles to an arithmetic progression -/
namespace Kourovka1489
open Finset
universe u
variable (G : Type u) [Group G] [Finite G] {p a b R : ℕ} {f e : ℕ → ℕ}

def FirstWide (p D : ℕ) : Prop :=
  1 ≤ D ∧ 2 ≤ width G p D ∧ ∀ k, 1 ≤ k → k < D → width G p k = 1

omit [Finite G] in
theorem firstWide_unique {D E : ℕ} (hd : FirstWide G p D) (he : FirstWide G p E) : D = E := by
  rcases lt_trichotomy D E with h|h|h
  · have := he.2.2 D hd.1 h
    have := hd.2.1
    omega
  · exact h
  · have := hd.2.2 E he.1 h
    have := he.2.1
    omega

variable (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
  (hs : ∀ k ≤ R+1, 1 ≤ e k ∧ e k ∈ doublesAt G p f b)
  (hn : ∀ k < R+1, e k < e (k+1) ∧ ∀ n, e k < n → n < e (k+1) → n ∉ doublesAt G p f b)
  (hsep : ∀ k < R, e k + 1 < e (k+1) →
    width G p 0 = 2 ∧ FirstWide G p (e (k+1)-e k-1))

include hp hG hf hs hn hsep in
theorem spaced_steps (hR : 6*a+16 ≤ R) (hend : f (Group.nilpotencyClass G) = a)
    (hlarge : 14*a+33 < p) :
    width G p 0 = 2 ∧ ∀ k < R, e k + 1 < e (k+1) := by
  have h0 : width G p 0 = 2 := by
    by_contra h
    have hstep (k : ℕ) (hk : k < R) : e (k+1) = e k + 1 := by
      have := (hn k (by omega)).1
      have hne : ¬ (e k + 1 < e (k+1)) := fun hl => h (hsep k hk hl).1
      omega
    have he (k : ℕ) (hk : k ≤ R) : e k = e 0 + k := by
      induction k with
      | zero => simp
      | succ k ih => rw [hstep k hk, ih (by omega)]; omega
    apply no_consecutive_run G hp hG hf hend hlarge (b:=b) (hs 0 (by omega)).1
    intro n h₁ h₂
    have hm := (hs (n-e 0) (by omega)).2
    rwa [he _ (by omega), Nat.add_sub_of_le h₁] at hm
  refine ⟨h0,?_⟩
  intro k hk
  have h1 := (hn k (by omega)).1
  have h2 := (hn (k+1) (by omega)).1
  change e (k+1) < e (k+2) at h2
  have hd := (hs k (by omega)).2
  have hm := (hs (k+1) (by omega)).2
  have he := (hs (k+2) (by omega)).2
  have hc := mem_range.mp (mem_filter.mp (mem_filter.mp he).1).1
  by_contra! h
  have heq : e (k+1) = e k + 1 := by omega
  rw [heq] at hm
  obtain ⟨h₁,h₂,-⟩ := double_interval G hp hG hf hd he (show e k ≤ e k+2 by omega) (by omega)
  exact Adjacent.no_free_after_pair G hp hG hf h0 hd hm (by omega) (h₂.trans h₁.symm)

include hp hG hf hs hn hsep in
theorem progression (hR : 6*a+20 ≤ R) (hend : f (Group.nilpotencyClass G) = a)
    (hlarge : 14*a+33 < p) (hk : Nat.card (ConjClasses G) < p^4) :
    ∃ D : ℕ, width G p 0 = 2 ∧ 3 ≤ D ∧ Odd D ∧ 2*D ≤ p ∧ FirstWide G p (D-1) ∧
      (∀ k ≤ R, e 0+k*D ∈ doublesAt G p f b) ∧
      (∀ k < R, ∀ q ≤ D-2, width G p (e 0+k*D+1+q) = 1) := by
  obtain ⟨h0,hgap⟩ := spaced_steps G hp hG hf hs hn hsep (by omega) hend hlarge
  let D := e 1-e 0
  have hs0 := hgap 0 (by omega)
  change e 0 + 1 < e 1 at hs0
  have hfD : FirstWide G p (D-1) := (hsep 0 (by omega) hs0).2
  have ho : Odd D := Nat.odd_iff.mpr
    (consecutive_doubles_odd G hp hG hf (hs 0 (by omega)).2 (hs 1 (by omega)).2
      (hn 0 (by omega)).1 (hn 0 (by omega)).2)
  have h3 : 3 ≤ D := by
    have he : D%2=1 := Nat.odd_iff.mp ho
    have : 2 ≤ D := by unfold D; omega
    omega
  have he (k : ℕ) (hk' : k ≤ R) : e k = e 0 + k*D := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hgap k hk'
      have he' := firstWide_unique G hfD (hsep k hk' hh).2
      have := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have hD : 2*D ≤ p := by
    have hm := (hs 20 (by omega)).2
    have ⟨hc,hd⟩ := mem_filter.mp (mem_filter.mp hm).1
    have ht := bound_terminal G hp (by omega) hG hk h0 (mem_range.mp hc) hd
    rw [he 20 (by omega)] at ht
    omega
  refine ⟨D,h0,h3,ho,hD,hfD,fun k h => by rw [← he k h]; exact (hs k (by omega)).2,?_⟩
  intro k h q hq
  let n := e 0 + k*D + 1 + q
  have hl : e k < n := by unfold n; rw [he k h.le]; omega
  have hu : n < e (k+1) := by unfold n; rw [he (k+1) h,Nat.succ_mul]; omega
  have hi := (hs k (by omega)).2
  have hj := (hs (k+1) (by omega)).2
  have hc := hu.trans (mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1)
  obtain ⟨h₁,h₂,-⟩ := double_interval G hp hG hf hi hj hl.le hu.le
  have := width_pos G hp hG hc
  change width G p n = 1
  by_contra! hne
  exact (hn k (by omega)).2 n hl hu (free_wide_mem G hp hG hf hc (by omega) h₁ h₂)

end Kourovka1489
