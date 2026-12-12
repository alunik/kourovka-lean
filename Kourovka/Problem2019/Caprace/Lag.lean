import Caprace.MarkedPath

/-! The same address can be reached at two depths from letters of different
initial heights. Coincidence with an earlier marked address determines each
digit from strictly earlier marked digits. -/

namespace Caprace.Spine
open Schreier Probe

theorem lag_digit {n R H t s j : ℕ} {σ : ℕ → Bool}
    (ht : H+t ≤ R) (hs : H+s ≤ R) (hst : s < t)
    (a z : Alpha n H σ) (hz : z.val.height = H)
    (x x' : Ray (width n σ) t) (v v' : Ray (width n σ) s)
    (he : addr ht a x = addr hs z v) (he' : addr ht a x' = addr hs z v')
    (hj : j < t) (hv : ∀ i : Fin s, i.val < j → v i = v' i) :
    x ⟨j,hj⟩ = x' ⟨j,hj⟩ := by
  have hh := congrArg Address.height he
  rw [addr_height,addr_height,hz] at hh
  let d := a.val.height+j
  have hz' : (branch σ z.val s v).digit d = (branch σ z.val s v').digit d := by
    by_cases hd : d < z.val.height
    · rw [branch_old _ _ _ _ hd,branch_old _ _ _ _ hd]
    · let i : Fin s := ⟨d-z.val.height,by dsimp [d] at *; omega⟩
      have hi : i.val < j := by dsimp [i,d] at *; omega
      have heq : d = z.val.height+i.val := by dsimp [i]; omega
      rw [heq,branch_digit,branch_digit,hv i hi]
  apply Fin.ext
  calc
    (x ⟨j,hj⟩).val = (addr ht a x).y.digit d := (branch_digit σ a.val x ⟨j,hj⟩).symm
    _ = (addr hs z v).y.digit d := congrArg (fun i : Address n R => i.y.digit d) he
    _ = (addr hs z v').y.digit d := hz'
    _ = (addr ht a x').y.digit d := congrArg (fun i : Address n R => i.y.digit d) he'.symm
    _ = (x' ⟨j,hj⟩).val := branch_digit σ a.val x' ⟨j,hj⟩

end Caprace.Spine
