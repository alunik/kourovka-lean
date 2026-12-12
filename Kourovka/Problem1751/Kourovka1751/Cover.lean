import Kourovka1751.PrefixImages
import Kourovka1751.CoverRefine

open Filter Topology Set
noncomputable section
namespace K1751
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LinearOrder I] [OrderBot I] {B : Subgroup G}

namespace CoverAux

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem countCoset (hB : (B : Set G).Countable) (s : Set G)
    (h : ∀ x ∈ s, ∀ y ∈ s, x⁻¹ * y ∈ B) : s.Countable := by
  rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he]
    exact countable_empty
  refine (hB.image (fun b => x * b)).mono ?_
  exact fun y hy => ⟨x⁻¹ * y, h x hx y hy, mul_inv_cancel_left x y⟩

omit [IsTopologicalGroup G] in
theorem equalCut (R : Ranks G I B) (W : Words R) (a : I) (x y : G) (m : ℕ)
    (hx : W.n a x = m) (hy : W.n a y = m)
    (hc : W.cut m x = W.cut m y) : R.r (x⁻¹ * y) ≤ a := by
  have h₁ := W.tail_mem a x
  have h₂ := W.tail_mem a y
  rw [hx, hc] at h₁
  rw [hy] at h₂
  have hh := R.mul ((W.cut m y)⁻¹ * x)⁻¹ ((W.cut m y)⁻¹ * y)
  rw [R.inv] at hh
  simpa [mul_assoc] using hh.trans (max_le h₁ h₂)

/-- When the cut is injective on C, the leading letters of y recover
y from yx⁻¹ as long as all the selected ranks are strictly above that of x. -/
theorem reduce (R : Ranks G I B) (W : Words R) (hf : ∀ d, (Pfx.images W d).Finite) (hp : Pseudo G)
    (m : ℕ) (a : I) (C : Set G) (hm : ∀ y ∈ C, W.n a y = m + 1)
    (hi : InjOn (W.cut (m+1)) C)
    (ih : ∀ (b : I) (s : Set G), (∀ y ∈ s, W.n b y ≤ m) → Covered s) :
    Covered C := by
  classical
  let f := Function.invFunOn (W.cut (m+1)) C
  apply avoid hp f _ (hf (m+1)) C
  intro T hT havoid
  obtain ⟨b,hu⟩ := Pfx.avoid_cut W (m+1) (f ⁻¹' T) havoid
  apply refineSmall (fun x : G => x⁻¹) continuous_inv T hu
  intro D hD hd
  rcases D.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he]
    exact count _ countable_empty
  let l := max b (R.r x)
  apply ih l D
  intro y hy
  by_contra! hlarge
  have hyC := hT (hD hy)
  have hstep : a ≤ R.r x := by
    by_contra! hlt
    have hh : W.n a x = 0 := (W.zero a x).mpr hlt.le
    rw [hm x (hT (hD hx))] at hh
    omega
  have hlen : W.n l y = m + 1 :=
    le_antisymm ((W.mono (hstep.trans (le_max_right ..)) y).trans (hm y hyC).le) hlarge
  obtain ⟨hnum,hcut⟩ := W.keep l y x⁻¹ ((R.inv x).le.trans (le_max_right _ _))
  rw [hlen] at hcut hnum
  have hn := hd y hy x hx
  rw [inv_inv] at hn
  have hl : m+1 ≤ W.n b (y*x⁻¹) :=
    hnum.ge.trans (W.mono (le_max_left _ _) _)
  apply hn hl
  change f (W.cut (m+1) (y*x⁻¹)) ∈ T
  rw [hcut]
  dsimp only [f]
  rw [hi.leftInvOn_invFunOn hyC]
  exact hD hy

/-- Induction is on the number of letters above the current rank bound.
The bound itself may increase after refinement. -/
theorem layers (R : Ranks G I B) (W : Words R) (hB : (B : Set G).Countable)
    (hf : ∀ d, (Pfx.images W d).Finite) (hp : Pseudo G) (m : ℕ) (a : I) (s : Set G)
    (h : ∀ x ∈ s, W.n a x ≤ m) : Covered s := by
  induction m generalizing a s with
  | zero =>
    apply refineSmall id continuous_id s (R.small a)
    intro t ht hd
    apply count
    apply countCoset hB
    intro x hx y hy
    apply hd x hx y hy
    have h₁ := (W.zero a x).mp (Nat.eq_zero_of_le_zero (h x (ht hx)))
    have h₂ := (W.zero a y).mp (Nat.eq_zero_of_le_zero (h y (ht hy)))
    apply (R.mul _ _).trans
    rw [R.inv]
    exact max_le h₁ h₂
  | succ m ih =>
    let S (i : ℕ) : Set G := {x ∈ s | W.n a x = i}
    apply split s S
    · intro i
      by_cases e : i = m+1
      · subst i
        apply refineSmall id continuous_id (S (m+1)) (R.small a)
        intro t ht hd
        apply fibers (W.cut (m+1))
        · intro x hx
          apply countCoset hB
          rintro y ⟨hy, hey⟩ z ⟨hz, hez⟩
          exact hd y hy z hz (equalCut R W a y z (m+1) (ht hy).2 (ht hz).2
            (hey.trans hez.symm))
        · intro C hC hi
          exact reduce R W hf hp m a C (fun _ hy => (ht (hC hy)).2) hi ih
      · apply ih a (S i)
        rintro x ⟨hx, he⟩
        have := h x hx
        omega
    · exact fun x hx => ⟨W.n a x, hx, rfl⟩

end CoverAux

theorem covered [T2Space G] [WellFoundedLT I] (R : Ranks G I B) (W : Words R)
    (hB : (B : Set G).Countable) (hf : ∀ d, (Pfx.images W d).Finite) (hp : Pseudo G) :
    Covered (Set.univ : Set G) := by
  apply CoverAux.split _ (fun m => {x | W.n ⊥ x ≤ m})
  · intro m
    exact CoverAux.layers R W hB hf hp m ⊥ _ (fun _ hx => hx)
  · exact fun x _ => ⟨W.n ⊥ x, Nat.le_refl (W.n ⊥ x)⟩

end K1751
