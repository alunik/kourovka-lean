import K2148.Separators
import K2148.ValEstimate
import K2148.Deep

/-! Construction of ordered marks from the forced-crossing property. -/
namespace K2148.Cay
open Classical Correction
noncomputable section
variable {G : Type} [Group G] {H : Subgroup G} {X Y : Cay G}
  {K : ℕ} {t : G → ℝ} {h : G} {L : ℝ}

def Forced.decorated (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (t : G → ℝ) (a b : G) : List ((G ⧸ H) × ℝ) :=
  (hf.seps hs a b).map (fun U => (U, Y.valAt t a b U))

@[simp] theorem Forced.fst (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (t : G → ℝ) (a b : G) :
    (hf.decorated hs t a b).map Prod.fst = hf.seps hs a b := by
  simp [decorated,Function.comp_def]

private theorem score_map {C : Type} [DecidableEq C] (l : List C) (v : C → ℝ) (U : C)
    (hn : l.Nodup) : score (l.map (fun x => (x,v x))) U = if U ∈ l then v U else 0 := by
  induction l with
  | nil => simp [score]
  | cons c l ih =>
    rw [List.nodup_cons] at hn
    have e := ih hn.2
    unfold score at *
    rw [List.map_cons,List.map_cons,List.sum_cons,e]
    by_cases he : U = c
    · subst c
      simp [hn.1]
    · simp [he, Ne.symm he]

theorem Forced.score (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (t : G → ℝ) (a b : G) (U : G ⧸ H) :
    Correction.score (hf.decorated hs t a b) U = X.contrib Y K t a b U := by
  have hn : (hf.seps hs a b).Nodup :=
    (hf.ordered_seps hs a b).increasing.imp (fun he e => (ne_of_lt he) (congrArg _ e))
  rw [decorated,score_map _ _ _ hn,contrib]
  simp only [hf.mem_seps hs]

theorem Forced.total_bound (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (ht : Coordinate H h t) (hL : 0 ≤ L)
    (hl : ∀ v w, X.d v w ≤ 2*K → |t (v⁻¹ * w)| ≤ L) (a b c : G)
    (W : Finset (G ⧸ H)) :
    (∑ U ∈ W, |X.contrib Y K t a b U + X.contrib Y K t b c U + X.contrib Y K t c a U|) ≤
    60 * L := by
  obtain ⟨S,hS,hcan⟩ := hf.exceptions hs a b c
  let F := fun U : G ⧸ H => |X.contrib Y K t a b U + X.contrib Y K t b c U + X.contrib Y K t c a U|
  have hz (U) (ho : U ∉ S) : F U = 0 := by
    unfold F
    rw [abs_eq_zero]
    by_cases hsep : X.Separator Y K a b U ∨ X.Separator Y K b c U ∨ X.Separator Y K c a U
    · rcases hcan U ho hsep with e|e|e
      · exact e.zero t
      · linarith only [e.zero t]
      · linarith only [e.zero t]
    · simp only [not_or] at hsep
      simp [contrib,hsep.1,hsep.2.1,hsep.2.2]
  change ∑ U ∈ W, F U ≤ _
  calc
    _ = ∑ U ∈ W ∩ S, F U := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro U hu ho
      exact hz U (fun h => ho (Finset.mem_inter.mpr ⟨hu,h⟩))
    _ ≤ ∑ _U ∈ W ∩ S, 6 * L := Finset.sum_le_sum fun U _ => hf.tri_le ht hL hl a b c U
    _ ≤ 60 * L := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have he : (((W ∩ S).card : ℕ) : ℝ) ≤ 10 := by
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hS
      nlinarith

def Forced.marking (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (ht : Coordinate H h t) (hL : 0 ≤ L)
    (hl : ∀ v w, X.d v w ≤ 2*K → |t (v⁻¹ * w)| ≤ L) :
    Marking G (G ⧸ H) (60*L) where
  d := Y.d
  δ := Y.dist
  marks := hf.decorated hs t
  self a := by simp [decorated,hf.seps_self hs]
  translate g a b := by
    simp only [decorated,hf.seps_translate hs,List.map_map,Function.comp_def,Y.valAt_translate]
  reverse a b := by
    simp only [decorated,hf.seps_reverse hs a b,← List.map_reverse,List.map_map,Function.comp_def,
      Y.valAt_reverse t a b]
  ordered a b := by rw [hf.fst]; exact hf.ordered_seps hs a b
  triangle a b c := by
    simp only [hf.score hs]
    exact hf.total_bound hs ht hL hl a b c _

theorem Forced.build (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (hp : X.Proper) (hh : h ∈ H) (ht : Coordinate H h t) :
    ∃ (B : ℝ) (_ : 0 ≤ B) (M : Marking G (G ⧸ H) B),
      PowerMarks M h ∧ ∀ a b, (M.marks a b).map Prod.fst = hf.seps hs a b := by
  obtain ⟨L,hL,hl⟩ := hp.localBound t K
  refine ⟨60*L,by positivity,hf.marking hs ht hL hl,?_,hf.fst hs t⟩
  intro a j hj
  have ha : At (QuotientGroup.mk a : G ⧸ H) a := rfl
  have hb : At (QuotientGroup.mk a : G ⧸ H) (a*h^j) := by
    unfold At
    symm
    exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact H.zpow_mem hh j)
  have hne : a ≠ a*h^j := by
    intro he
    have e : h ^ j = 1 := mul_left_cancel (show a*h^j = a*1 by simp [← he])
    have hzero : t 1 = 0 := by simpa using ht.power 0
    have hhi := ht.power j
    rw [e,hzero] at hhi
    exact hj (by exact_mod_cast hhi.symm)
  change hf.decorated hs t a (a*h^j) = _
  rw [decorated,hf.seps_same hs hne ha hb,List.map_singleton,valAt,
    Y.pick_same t _ _ _ ha hb,Y.pick_same t _ _ _ hb ha, inv_mul_cancel_left,
    mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,← zpow_neg,ht.power,ht.power,Int.cast_neg]
  congr 2
  ring

end
end K2148.Cay
