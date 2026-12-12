import Kourovka1490.Shift
import Kourovka1490.Nonzero
import Kourovka1490.SpectralGroup

namespace Kourovka1490.Gap
open Kourovka1489 Finset
open scoped commutatorElement
universe u

theorem last_wide {p b M : ℕ} {G : Type u} [Group G] [Finite G]
    (hp : p.Prime) (hg : IsPGroup p G)
    (hb : 1 ≤ b) (hb' : b < M) (hM : M ≤ Group.nilpotencyClass G)
    (hw : ∀ i, b ≤ i → i < M → width G p i = 1)
    (hbad : ¬ (width G p 0 = 2 ∧ ∀ i, 1 ≤ i → i < b → width G p i = 1)) :
    ∃ i, i < b ∧ (if i = 0 then 3 else 2) ≤ width G p i ∧
      ∀ j, i < j → j < M → width G p j = 1 := by
  classical
  let S := (range b).filter (fun i => (if i = 0 then 3 else 2) ≤ width G p i)
  have mem (i : ℕ) : i ∈ S ↔ i < b ∧ (if i = 0 then 3 else 2) ≤ width G p i := by
    simp [S]
  have hs : S.Nonempty := by
    by_contra hemp
    apply hbad
    constructor
    · have h := two_le_first_width G hp hg (by omega)
      by_contra hh
      exact hemp ⟨0,(mem 0).mpr ⟨by omega,by rw [if_pos rfl]; omega⟩⟩
    · intro i hi hi'
      have h := width_pos G hp hg (i:=i) (by omega)
      by_contra hh
      exact hemp ⟨i,(mem i).mpr ⟨hi',by rw [if_neg (by omega)]; omega⟩⟩
  obtain ⟨hi,hh⟩ := (mem _).mp (S.max'_mem hs)
  refine ⟨S.max' hs,hi,hh,?_⟩
  intro j hj hj'
  by_cases h : b ≤ j
  · exact hw j h hj'
  have hpos := width_pos G hp hg (i:=j) (by omega)
  by_contra hne
  have hjS : j ∈ S := (mem _).mpr ⟨by omega,by rw [if_neg (by omega)]; omega⟩
  exact (Nat.not_le.mpr hj) (S.le_max' j hjS)

theorem fixed_gap : FixedGap.{u} := by
  intro a R b hb
  let M := max (Spectral.cutoff b R) (2*b+R+10)
  have hM : 2*b+R+10 ≤ M := le_max_right _ _
  have hcut : Spectral.cutoff b R ≤ M := le_max_left _ _
  refine ⟨M+1,max (M+2) (2*3^R+1+a+2),?_⟩
  intro p m hp hp' G _ _ hm _hk hR d hd hbd hd' _hwd hk he hw
  let : Fact p.Prime := ⟨hp⟩
  have hg : IsPGroup p G := IsPGroup.of_card hm
  have hlarge : 2*3^R+1+a+1 < p := by omega
  by_contra bad
  obtain ⟨i,hi,hwid,hw'⟩ := last_wide hp hg hb (by omega) (by omega) hw bad
  obtain ⟨x,z,hz,hc,ht,hx⟩ :=
    choose_xz hp hg hi hwid hw' (by omega) (by omega) (by omega)
  obtain ⟨e,hl,hs⟩ := make_chain (b:=b) (M:=M) (x:=x) hp hg (by omega) (by omega)
    (fun j hj hj' => hw j hj (by omega)) (fun j hj => hx j (by omega))
  have hn := action_nonzero hp hlarge hm hR hd' hk (by omega) (hl b le_rfl (by omega)).single he hz
  obtain ⟨k,hk2,hk',c,hc',hz'⟩ := shifted hp hg (by omega : 2*b+R+6 ≤ M) hl hs hc ht hn
  refine Spectral.group_obstruction (x:=x) hp hg (by omega) hcut hk2 hk' ?_ hl ?_ hz' hc'
  · intro j _ hj
    exact commutator_nonzero hp hlarge hm hR hd' hk (by omega)
  · intro j hj hj'
    refine ⟨fun y hy => Subgroup.commutator_mem_commutator hy (Subgroup.mem_top x),?_⟩
    rw [← hs j hj]
    exact (hl _ (by omega) hj').one

#print axioms fixed_gap
end Kourovka1490.Gap

