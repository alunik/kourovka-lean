import Mathlib.GroupTheory.FreeGroup.Reduce

namespace K1341
open FreeGroup

theorem genCentral (i : ℕ) (g : FreeGroup ℕ) (h : g * of i = of i * g) :
    ∃ m : ℤ, g = of i ^ m := by
  have hall : ∀ x ∈ g.toWord, x.1 = i := by
    intro x hx
    by_contra he
    have e := congrArg (fun w : FreeGroup ℕ => w.toWord.idxOf x) h
    rw [idxOf_toWord_mul_of_eq g he hx, idxOf_toWord_of_mul_eq g he] at e
    split at e
    · rename_i hhead
      have hz : g.toWord.idxOf x = 0 := by omega
      cases ht : g.toWord with
      | nil => simp [ht] at hx
      | cons y ys =>
        simp [ht] at hhead
        subst y
        simp [ht, Ne.symm (show x ≠ (i, false) by grind)] at hz
    · omega
  suffices ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 = i) → ∃ m : ℤ, mk l = of i ^ m by
    simpa only [mk_toWord] using this g.toWord hall
  intro l
  induction l with
  | nil => exact fun _ => ⟨0, by rw [zpow_zero]; rfl⟩
  | cons x l ih =>
    intro hh
    obtain ⟨a,b⟩ := x
    have ha : a = i := hh (a,b) (by simp)
    subst a
    obtain ⟨m,hm⟩ := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    change ∃ n : ℤ, mk [(i,b)] * mk l = of i ^ n
    rw [hm]
    cases b
    · exact ⟨-1 + m, by rw [zpow_add, zpow_neg_one]; rfl⟩
    · exact ⟨1 + m, by rw [zpow_add, zpow_one]; rfl⟩

end K1341
