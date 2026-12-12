import Caprace.RawReturn
import Caprace.Marked
import Caprace.MarkedFinish

/-! The marked estimate, with regularity imposed on the actual forest. -/
set_option autoImplicit false
open scoped Classical
namespace Caprace.Spine

theorem marked_estimate (n R L : ℕ) (hd : 401 ≤ n+1) :
    MarkedBound n R L (Probe.regular n R L) := by
  apply marked_of_intervals hd
  intro H N σ C hn hL hk hN hR hg
  exact ⟨C.raw_return hd hn hL hk hN hR hg, C.raw_stale hd hR, C.raw_target hd hR⟩

end Caprace.Spine
#print axioms Caprace.Spine.marked_estimate
