import K814.Numbering
import K814.Polynomial

namespace K814
open scoped Classical
def Active {G : Type} (w : G → ℕ) (i : ℕ) : Prop := i ≠ 0 ∧ ∃ x, w x = i

structure Chart {G : Type} [Group G] (w : G → ℕ) where
  c : G → IVec
  d : IVec → G
  one : ∀ i, c 1 i = 0
  dc : ∀ x, d (c x) = x
  cd : ∀ z i, c (d z) i = if Active w i then z i else 0
  above : ∀ x i, w x < i → c x i = 0
  lead : ∀ x, x ≠ 1 → c x (w x) ≠ 0
  sum : ∀ x y i, w x ≤ i ∨ w y ≤ i → c (x*y) i = c x i + c y i
  corr : ∀ {X J : Type} (v : J → X → ℚ) (x y : X → G) (i : ℕ),
    (∀ j, i < j → Pol v (fun t => (c (x t) j : ℚ))) →
    (∀ j, i < j → Pol v (fun t => (c (y t) j : ℚ))) →
    Pol v (fun t => (c (x t * y t) i : ℚ) - c (x t) i - c (y t) i)

namespace Chart
variable {G : Type} [Group G] {w : G → ℕ} (C : Chart w)

theorem inactive (x : G) {i : ℕ} (hi : ¬ Active w i) : C.c x i = 0 := by
  simpa only [C.dc,ite_eq_right hi] using C.cd (C.c x) i

theorem active (z : IVec) {i : ℕ} (hi : Active w i) : C.c (C.d z) i = z i := by
  rw [C.cd,ite_eq_left hi]

theorem inj : Function.Injective C.c := Function.LeftInverse.injective C.dc

theorem d_congr {x y : IVec} (h : ∀ i, Active w i → x i = y i) : C.d x = C.d y := by
  apply C.inj
  funext i
  by_cases e : Active w i
  · rw [C.active _ e,C.active _ e,h i e]
  · rw [C.inactive _ e,C.inactive _ e]

theorem le_of_above (x : G) (i : ℕ) (h : ∀ j, i < j → C.c x j = 0) (h₀ : w 1 = 0) :
    w x ≤ i := by
  by_contra! ne
  by_cases e : x = 1
  · rw [e,h₀] at ne; omega
  exact C.lead x e (h _ ne)

def delta (i : ℕ) : IVec := fun j => if i = j then 1 else 0

theorem basis {i : ℕ} (hi : Active w i) (h₀ : w 1 = 0) :
    ∃ x, w x = i ∧ C.c x i = 1 := by
  have hc : C.c (C.d (delta i)) i = 1 := by rw [C.active _ hi]; simp [delta]
  refine ⟨_,le_antisymm (C.le_of_above _ i ?_ h₀) ?_,hc⟩
  · intro j hj; rw [C.cd]; simp [delta,hj.ne]
  · by_contra! e; rw [C.above _ _ e] at hc; contradiction

end Chart
end K814
