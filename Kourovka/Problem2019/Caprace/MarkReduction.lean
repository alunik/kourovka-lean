import Caprace.Observe
import Caprace.Policy
import Caprace.Evolution

/-! A prescribed sequence of transition signs reduces to the marked-letter test. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Caprace
open Schreier Probe ExcTree

variable {n R : ℕ} {Gd : Finset (Forest n R)}

/-- All levels visited in a test occur in the finite cutoff. -/
def MarkBound (Gd : Finset (Forest n R)) : Prop :=
  ∀ (D : Forest n R) (H N k : ℕ) (σ : ℕ → Bool) (z : Signed (Letter n (σ 0)))
    (U : List (Signed (Letter n (σ 0)))) (v tgt : Ports n R k σ),
    H+k ≤ R → H+k ≤ N → k < N → N ≤ 2*R → z.1.height = H →
    (∀ a ∈ U, a.1.height ≤ H) → Red (z::U) → (z::U).length ≤ N →
    uProb (fun W => let E := D.splice H W;
                     E ∈ Gd ∧ readPerm (action σ E k) (z::U) (enter H v E) = enter H tgt E) ≤
      Rates.pref (n+1) N * Rates.σ (n+1)^k

theorem block_bound (hm : MarkBound Gd) (D : Forest n R) (H N k : ℕ)
    (σ : ℕ → Bool) (w : List (Signed (Letter n (σ 0)))) (v tgt : Ports n R k σ)
    (hR : H+k ≤ R) (hN : H+k ≤ N) (hk : k < N) (hL : N ≤ 2*R)
    (he : ∃ a ∈ w, a.1.height = H) (hu : ∀ a ∈ w, a.1.height ≤ H)
    (hr : Red w) (hl : w.length ≤ N) :
    uProb (fun W => let E := D.splice H W;
                     E ∈ Gd ∧ readPerm (action σ E k) w (enter H v E) = enter H tgt E) ≤
      Rates.pref (n+1) N * Rates.σ (n+1)^k := by
  obtain ⟨l,z,u,rfl,hlo,hz⟩ := choose_mark hu he
  rw [List.length_append] at hl
  have hi := hm D H N k σ z u (via H l v) tgt hR hN hk hL hz
    (fun a ha => hu a (by simp [ha])) (List.IsChain.right_of_append hr) (by omega)
  refine le_trans (uProb_mono ?_) hi
  intro W ht
  dsimp only at ht ⊢
  refine ⟨ht.1,?_⟩
  rw [enter_via _ _ _ _ hlo]
  simpa only [readPerm_append, Equiv.trans_apply] using ht.2

theorem candidate_facts {b : ExcTree} (hb : b ∈ candidates n R) :
    0 < b.height ∧ b.height ≤ b.bCount ∧ b.bCount ≤ R := by
  obtain ⟨hp,hr,_⟩ := mem_filter.mp hb
  obtain ⟨⟨s,ts,rfl⟩,hh⟩ := mem_pool_iff.mp hp
  rw [length_word] at hh
  exact ⟨by simp, retained_height_le_bCount (Nat.succ_pos n) hr, by omega⟩

theorem core_facts {D : Schreier.Data n} {b : ExcTree} {m : Marked n}
    (h : D.Valid b m) (hb : 0 < b.height) :
    (∃ a ∈ Data.flipWord m.core, a.1.height = b.height) ∧
    (∀ a ∈ Data.flipWord m.core, a.1.height ≤ b.height) ∧
    Red (Data.flipWord m.core) ∧ (Data.flipWord m.core).length ≤ b.bCount := by
  refine ⟨?_,?_,Data.flipWord_red h.red,by rw [Data.flipWord_length]; exact h.length_le⟩
  · obtain ⟨a,ha,he⟩ := h.core_height hb
    exact ⟨(a.1,!a.2),List.mem_map_of_mem (f := fun z => (z.1,!z.2)) ha,he⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact h.core_bound a ha

end Caprace
