import K1537.Projection
import K1537.Meet

namespace K1537
open Subgroup MeetAux
universe u
variable {G : Type u} [Group G]

def Bad (X : Set G) (H : Subgroup G) : Prop :=
  (∃ s : Set G, s.Finite ∧ s ⊆ X ∧ closure s = H) ∧ ¬ Group.IsNilpotent H

lemma bad_sub {X : Set G} {H : Subgroup G} (hg : Gen X H) (hn : ¬ LN H) :
    ∃ B ≤ H, Bad X B := by
  by_contra h
  apply hn
  have he : LN (closure (X ∩ (H : Set G))) := by
    apply ln_generated
    intro t ht hs
    by_contra hnil
    exact h ⟨closure t, (closure_le H).mpr (fun x htx => (hs htx).2),
      ⟨t,ht,fun x htx => (hs htx).1,rfl⟩,hnil⟩
  rwa [show closure (X ∩ (H : Set G)) = H from hg] at he

lemma pick (mc : MC G) {X : Set G} (hn : ¬ LN (closure X)) :
    ∃ H : Subgroup G, Bad X H ∧ ∃ d : ℕ, ∀ B ≤ H, Bad X B →
      cent (der B (d+1)) ≤ cent (der H d) := by
  let F : Set (Subgroup G) := {A | ∃ H, Bad X H ∧ ∃ d, cent (der H d) = A}
  obtain ⟨B,_,hb⟩ := bad_sub (gen_of X (Set.Subset.refl _)) hn
  obtain ⟨_,⟨H,hH,d,rfl⟩,hd⟩ :=
    maxCent mc F ⟨_,B,hb,0,rfl⟩ (by rintro _ ⟨J,_,e,rfl⟩; exact ⟨der J e,rfl⟩)
  exact ⟨H,hH,d,fun A ha hA => hd _ ⟨A,hA,d+1,rfl⟩
    (cent_rev ((der_anti A d).trans (der_mono ha d)))⟩

theorem reduction (tn : SolubleStep.{u}) (ta : AccStep.{u})
    (mc : MC G) {X : Set G} (hx : Invar X) (he : Engel X)
    (hh : ∀ S : Subgroup G, LN S → Hyper S) :
    LN (closure X) ∧ Hyper (closure X) := by
  suffices LN (closure X) from ⟨this,hh _ this⟩
  by_contra hn
  obtain ⟨H,⟨⟨s,hs,hsx,rfl⟩,hbad⟩,d,hd⟩ := pick mc hn
  let H := closure s
  let C := der H d
  have hN : NilFin X := tn hx he
  have hns : ¬ Group.IsSolvable H := fun h => hbad (hN s hs hsx h)
  have hnl : ¬ LN H := fun h => hbad (h s hs subset_closure)
  obtain ⟨F,hne,hF,hunion⟩ :=
    meet_family hx he hN hh H (gen_of s hsx) hnl
  obtain ⟨I,hi,hopt⟩ := simultaneous mc hne
    (fun A ha => (hF A ha).2.1) (bounded_der tn ta hx he hs hsx d)
  let T := {J ∈ F | I ≤ J}
  have hiT : I ∈ T := ⟨hi,le_rfl⟩
  have hih := (hF I hi).2.1
  have hPH : sSup T ≤ H := sSup_le fun J hj => (hF J hj.1).2.1
  have hPG : Gen X (sSup T) := gen_sup fun J hj => (hF J hj.1).1
  obtain ⟨B,hBP,hB⟩ := bad_sub hPG (hunion I hi)
  let U := der B d
  let K := I ⊓ C
  have hBH := hBP.trans hPH
  have hm : cent ⁅U,U⁆ ≤ cent C := hd B hBH hB
  have hu : U ≤ ⨆ J : T, J.val ⊓ C :=
    (le_inf ((der_le B d).trans hBP) (der_mono hBH d)).trans
      (collect hiT (fun _ hj => hj.2) hih (der_norm H d)
        (fun J hj => (hopt J hj.1 hj.2).1))
  have hrel : U ≤ relative (K ⊓ relative K (cent K)) (cent K) := by
    refine hu.trans (iSup_le fun J => ?_)
    have h := (hopt J.val J.property.1 J.property.2).2
    exact layers_transfer (inf_le_inf_right C J.property.2) h.1 h.2
  have hL : cent K ≤ cent C := by
    have hw : U ≤ cent (cent K) := fun _ ha => (hrel ha).1
    exact (swap_cent hw).trans ((cent_rev (der_anti B d)).trans hm)
  have hK : LN K := fun t ht h => (hF I hi).2.2 t ht (fun _ hy => (h hy).1)
  exact layer_contra (show K ≤ C from inf_le_right) (nonsol_der hns d) (hh K hK) hL hm hrel

end K1537
