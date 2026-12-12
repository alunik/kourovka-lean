import Caprace.MarkReduction
import Caprace.MarkedBound
import Caprace.Trajectory

/-! The marked-letter estimate implies the fixed-sign estimate on every
successful chain. Both uses of the forest are conditioned on the same history. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Caprace
open Schreier Probe ExcTree

variable {n R k : ℕ} [NeZero n] {Gd : Finset (Forest n R)} {σ : ℕ → Bool}

/-- The marked-letter estimate takes digits at every level. The finite
trajectory uses only the first k, so all later digits may be set to zero. -/
private def padPorts (p : Ports n R k σ) (i : ℕ) (E : Forest n R) : Fin (width n σ i) :=
  if h : i < k then p ⟨i,h⟩ E else
    ⟨0,by unfold width size; split; exact Nat.succ_pos _; exact NeZero.pos n⟩

private theorem enter_padPorts (p : Ports n R k σ) (H : ℕ) (E : Forest n R) :
    (fun i : Fin k => padPorts p i.val (E.history (H+i.val))) = enter H p E := by
  funext i
  simp only [padPorts,enter,dite_eq_left i.isLt]

theorem mark_of_bounded (hm : Spine.MarkedBound n R (2*R) Gd) : MarkBound Gd := by
  intro D H N k σ z U v tgt hR hN hk hL hz hu hr hl
  obtain ⟨V,hV⟩ := Spine.exists_erase U hu
  let z' : Signed (Spine.Alpha n H σ) := (⟨z.1,hz.le⟩,z.2)
  have he : Spine.erase (z'::V) = z::U := by
    change z :: Spine.erase V = _
    rw [hV]
  have hr' : Red (z'::V) := (Spine.red_erase _).mp (by rw [he]; exact hr)
  have hl' : V.length ≤ N := by
    have he' := congrArg List.length hV
    simp only [Spine.erase,List.length_map] at he'
    rw [List.length_cons] at hl
    omega
  have hh := hm D H N k σ z' V (padPorts v) (padPorts tgt) (by omega) hL hR
    (by omega) hk.le hz hr' hl'
  refine le_trans (uProb_mono ?_) hh
  intro W hw
  dsimp only at hw ⊢
  rw [← Spine.read_erase,he,enter_padPorts,enter_padPorts]
  exact hw

theorem spine_of_mark (hm : MarkBound Gd) : ExcTree.SpineBound Gd := by
  intro b hb k hk π s D hs
  obtain ⟨hpos,hheight,hR⟩ := candidate_facts hb
  obtain ⟨he,hu,hr,hl⟩ := core_facts (Data.initial_valid hs hpos) hpos
  let q (i : ℕ) := if h : i < k then s ⟨i,h⟩ else false
  let σ := Data.tags (D.data.initial b) q
  obtain ⟨v,tgt,hrun⟩ := Data.trajectory D b hpos (fun i E => (π i E).val) q
  have hh := block_bound hm D b.height (b.bCount+k) k σ (Data.flipWord (D.data.initial b).core)
    v tgt hk (by omega) (by omega) (by omega) he hu hr (hl.trans (Nat.le_add_right _ _))
  refine le_trans (uProb_mono ?_) hh
  intro W hw
  obtain ⟨⟨hg,_,hlow,hpass⟩,ht⟩ := hw
  refine ⟨hg,hrun _ (Forest.history_splice D W b.height) hlow ?_ hpass⟩
  intro i
  rw [show q i.val = s i by simp [q,i.isLt]]
  exact ht i

end Caprace
