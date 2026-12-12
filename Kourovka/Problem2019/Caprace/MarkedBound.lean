import Caprace.MarkedPath

/-! Interface for the estimate with a single specified highest occurrence. -/
set_option autoImplicit false
open scoped Classical
open Finset
namespace Caprace.Spine
open Probe

def MarkedBound (n R L : ℕ) (Gd : Finset (Forest n R)) : Prop :=
  ∀ (D : Forest n R) (H N k : ℕ) (σ : ℕ → Bool) (z : Signed (Alpha n H σ))
    (U : Word n H σ) (v tgt : (i : ℕ) → Forest n R → Fin (width n σ i)),
    1 ≤ N → N ≤ L → H+k ≤ R → H+k ≤ N+1 → k ≤ N →
    z.1.val.height = H → Red (z::U) → U.length ≤ N →
    uProb (fun W =>
      let E := Forest.splice D H W
      E ∈ Gd ∧ readPerm (act σ H E k) (z::U) (fun i : Fin k => v i.val (E.history (H+i.val))) =
        (fun i : Fin k => tgt i.val (E.history (H+i.val)))) ≤
      Rates.pref (n+1) N * Rates.σ (n+1)^k

end Caprace.Spine
