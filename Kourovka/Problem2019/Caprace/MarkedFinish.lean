import Caprace.Intervals
import Caprace.MarkedBound

/-! Pass from the three interval estimates to a complete marked word.
Regularity at an intermediate time only demands a regular completion. -/
set_option autoImplicit false
open scoped Classical
namespace Caprace.Spine

variable {n R L : ℕ}

theorem marked_of_intervals (hd : 401 ≤ n+1)
    (h : ∀ {H N : ℕ} {σ : ℕ → Bool} (C : Context n R H σ),
      1 ≤ N → N ≤ L → C.limit ≤ N → H+C.limit ≤ N+1 → H+C.limit ≤ R →
      (∀ D ∈ C.good, Probe.Regular D L) → C.RawReturn N ∧ C.RawStale N ∧ C.RawTarget) :
    MarkedBound n R L (Probe.regular n R L) := by
  intro D H N k σ z U v tgt hn hL hR hN hk hz hr hl
  let C : Context n R H σ := ⟨D,k,Probe.regular n R L,z,hz,v,tgt⟩
  obtain ⟨hret,hst,htg⟩ := h C hn hL hk hN hR (fun _ hD => Probe.mem_regular.mp hD)
  have hb := C.model.bound hd (C.intervals hd hret hst htg) U hr hl k hk
  refine le_trans (uProb_mono ?_) hb
  intro W ht
  exact ⟨⟨le_refl _,C.real W,ht.1,rfl⟩,ht.2⟩

end Caprace.Spine
