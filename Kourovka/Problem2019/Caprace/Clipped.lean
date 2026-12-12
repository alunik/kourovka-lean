import Caprace.Sparse
import Caprace.MarkedPath
import Caprace.Observe

/-! # The sparse-change comparison uses only the exposed history -/

noncomputable section
namespace Caprace.Spine
open Probe

variable {n R L N H t k : ℕ} {D E W : Forest n R} {σ : ℕ → Bool}

/-- Replace the untouched future of E by that of a regular witness D.
Only differences already present between W and E can remain. -/
theorem clip_sparse {j : ℕ} (hsp : Forest.Sparse W E) (hw : D.history j = W.history j) :
    Forest.Sparse D (Forest.splice E j D) := by
  have hdiff : ∀ a, D a ≠ Forest.splice E j D a → W a ≠ E a := by
    intro a ha
    by_cases h : a.height < j
    · rwa [Forest.splice_lt _ _ h, Forest.history_eq_iff.mp hw a h] at ha
    · exact (ha (Forest.splice_ge E D (le_of_not_gt h)).symm).elim
  exact fun a b ha hb => hsp a b (hdiff a ha) (hdiff b hb)

/-- Return bound for a bounded-alphabet auxiliary test. The actual
trajectory W only needs a regular completion D through the endpoint.
The reference forest E can depend on every earlier marked choice. -/
theorem clipped_return (hd : 401 ≤ n+1) (hreg : Probe.Regular D L)
    (hsp : Forest.Sparse W E) (hw : D.history (H+(t+k)) = W.history (H+(t+k)))
    (hn : 1 ≤ N) (hL : N ≤ L) (hk : t+k ≤ N)
    (hN : H+(t+k) ≤ N+1) (hR : H+(t+k) ≤ R)
    (U : Word n H σ) (hr : Red U) (hne : U ≠ []) (hlen : U.length ≤ N)
    (x : Ray (Probe.width n σ) t) :
    uProb (fun y : Ray (fun i => Probe.width n σ (t+i)) k =>
      let z := (Ray.split (Probe.width n σ) t k).symm (x,y)
      readPerm (act σ H E (t+k)) U z = z) ≤
        Rates.F (n+1) N * Rates.ρ (n+1)^k := by
  have hh : ∀ z ∈ erase U, z.1.height + (t+k) ≤ H+(t+k) :=
    fun z hz => Nat.add_le_add_right (bounded_erase U z hz) _
  have he := Probe.sparse_return hd hreg (clip_sparse hsp hw) hn hL hk σ (erase U)
    ((red_erase U).mpr hr) (by simpa [erase] using hne) (by simpa [erase] using hlen)
    (fun z hz => (hh z hz).trans hN)
    (fun z hz => (hh z hz).trans (hR.trans (Nat.le_succ R))) x
  have hp := read_past σ (t+k) (Forest.history_splice E D (H+(t+k))) (erase U) hh
  rw [hp,read_erase] at he
  exact he

end Caprace.Spine

