import K739.Gauge
import K739.Relations

noncomputable section
open Equiv
namespace K739

theorem principal_iff_test {p s t : ℕ} [Fact p.Prime]
    (q : Pres p s t →* Perm (Pt p))
    (ha : q (PresentedGroup.of false) = A p)
    (hb : q (PresentedGroup.of true) = B p) :
    AllPrincipal q ↔ Test p s t := by
  let a : Pres p s t := PresentedGroup.of false
  let b : Pres p s t := PresentedGroup.of true
  change q a = A p at ha
  change q b = B p at hb
  constructor
  · intro H y hy hg
    rw [← ha, ← hb] at hy
    obtain ⟨c,hc,h₁,h₂⟩ := (rows_iff q y).mp hy
    obtain ⟨z,hz⟩ := H c hc
    have hA : act (A p) z = z := by
      rw [← ha]
      exact (sub_eq_zero.mp ((hz a).symm.trans h₁)).symm
    have hB : y = z - act (B p) z := by
      rw [← hb]
      exact h₂.symm.trans (hz b)
    rw [hB] at hg ⊢
    exact gauge_unique z hA hg
  · intro H c hc
    have hpow : a^p = 1 := by
      have he : (FreeGroup.of false)^p ∈ rels p s t := by simp [rels]
      have h := PresentedGroup.one_of_mem he
      rw [map_pow] at h
      exact h
    obtain ⟨z,hz⟩ := norm_generator hc a (Fact.out : Nat.Prime p).pos hpow
    let d := fun g => c g - (z - act (q g) z)
    have hd : Cross q d := gauge_adjust hc z
    have hda : d a = 0 := sub_eq_zero.mpr hz
    obtain ⟨v,hv,hg⟩ := gauge_exists (d b)
    rw [← ha] at hv
    rw [← hb] at hg
    let f := fun g => d g - (v - act (q g) v)
    have hf : Cross q f := gauge_adjust hd v
    have hfa : f a = 0 := by simp [f, hda, hv]
    have hfb : f b = 0 := by
      apply H
      · rw [← ha, ← hb]
        exact (rows_iff q (f b)).mpr ⟨f,hf,hfa,rfl⟩
      · exact fun u => sub_eq_zero.mpr (hg u).symm
    have he : f = fun _ => 0 :=
      cross_ext q hf (by intro g k; simp) hfa hfb
    refine ⟨z + v, fun g => ?_⟩
    have hh : c g - (z - act (q g) z) = v - act (q g) v :=
      sub_eq_zero.mp (congrFun he g)
    rw [act_add, ← sub_add_cancel (c g) (z - act (q g) z), hh]
    abel

end K739
