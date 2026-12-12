import K1618.Bridge
import K1618.Signed
import K1618.Positive
import K1618.Shift
import K1618.MaxResult

/-! From the signed layers to a two-generator example, uniformly in the length. -/
namespace K1618

/-- All the information from one stage needed to continue the tower. -/
def Tower (m : ℕ) : Prop :=
  ∃ (Q A : Type) (_ : Group Q) (_ : AddCommGroup A) (_ : LinearOrder Q) (_ : MulLeftMono Q)
    (S : Stage Q A) (_ : Signed S),
    S.Generates ∧ Subgroup.derivedSeries Q m = ⊥ ∧ Subgroup.derivedSeries Q (m-1) ≠ ⊥

private theorem below_nontrivial {Q A : Type} [Group Q] [AddCommGroup A]
    {S : Stage Q A} {D : Signed S} {m : ℕ} (U : Deep D m) :
    Subgroup.derivedSeries Q (m-1) ≠ ⊥ := by
  intro h
  have ha := U.mem
  rw [h, Subgroup.mem_bot] at ha
  have he := congrArg S.hd ha
  rw [S.hd_base, S.hd_one] at he
  have hd := U.da
  rw [he, map_zero] at hd
  exact zero_ne_one hd

private theorem growTower (m : ℕ) (hm : 2 ≤ m) (ht : Tower m) :
    Tower (m+1) ∧ Answer (m+3) := by
  obtain ⟨Q,A,g,a,o,l,S,D,hg,hu,hl⟩ := ht
  obtain ⟨R,C,g',a',o',l',P,D',hg',hu',⟨U⟩⟩ := signed_step D hg m hm hu hl
  refine ⟨⟨R,C,g',a',o',l',P,D',hg',hu',below_nontrivial U⟩, ?_⟩
  obtain ⟨B,ab,ob,isb,E,hp⟩ := positive_step U
  let _ : MulLeftMono (Seq E ℤ) := Seq.mulLeftMono E hp.mono
  obtain ⟨G,gs,os,ls,rs,h,t,T,r⟩ := Shift.result (Seq.spec E hp.nonzero) hp hg'
    (by omega) (Seq.upper E ℤ hu')
  exact max_result r

theorem from_base (hb : Tower 2) (n : ℕ) (hn : 4 < n) : Answer n := by
  have aux (m : ℕ) (hm : 2 ≤ m) : Tower m := by
    induction m, hm using Nat.le_induction with
    | base => exact hb
    | succ m hm ih => exact (growTower m hm ih).1
  have hm : 2 ≤ n - 3 := by omega
  have h := (growTower (n-3) hm (aux (n-3) hm)).2
  rwa [Nat.sub_add_cancel (by omega : 3 ≤ n)] at h
end K1618
