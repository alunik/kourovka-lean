import K1352.Forest
import Mathlib.Data.Finset.Max

namespace K1352.Forest

variable {I X : Type} {T : I → Theory} (F : Forest T X)

def avoids (n : ℕ) (x : X) : Prop := F.supported x {k | k ≠ n}

theorem sum_support_mono {x : X} {s t : Set ℕ} (h : F.supported x s) (hst : s ⊆ t) :
    F.supported x t := by
  intro f g hf hg hfg
  exact h f g hf hg fun n hn => hfg n (hst hn)

private theorem gather_support (a : Finset X)
    (h : ∀ x ∈ a, ∃ b : Finset ℕ, F.supported x ↑b) :
    ∃ b : Finset ℕ, ∀ x ∈ a, F.supported x ↑b := by
  classical
  induction a using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert x a _ ih =>
    obtain ⟨b, hb⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨c, hc⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    refine ⟨b ∪ c, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hya
    · exact F.sum_support_mono hb fun i hi => Finset.mem_union.mpr (.inl hi)
    · exact F.sum_support_mono (hc y hya) fun i hi => Finset.mem_union.mpr (.inr hi)

theorem sum_finite_support (x : X) :
    ∃ b : Finset ℕ, F.supported x ↑b ∧ ∀ y ∈ F.kids x, F.supported y ↑b := by
  induction x using (measure F.ht).wf.induction with
  | h x ih =>
    cases hr : F.root x with
    | none =>
      obtain ⟨n,rfl⟩ := F.isVar x hr
      refine ⟨{n}, ?_, by simp [F.vkids]⟩
      intro f g _ _ hfg
      exact hfg n (by simp)
    | some i =>
      obtain ⟨b, hb⟩ := F.gather_support (F.kids x) (by
        intro y hy
        obtain ⟨a, ha, _⟩ := ih y (F.lower hy)
        exact ⟨a, ha⟩)
      refine ⟨b, ?_, hb⟩
      intro f g hf hg hfg
      exact F.det hr (hf i) (hg i) fun y hy => hb y hy f g hf hg hfg

end K1352.Forest
