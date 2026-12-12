import K855.LawTrace

noncomputable section
namespace K855.Word
universe u v
open scoped Classical
open FreeGroup

variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

/-- Number the variables of a finite tagged word, using numbers below its length. -/
def index (s : Finset α) (p : α) : ℕ :=
  if h : p ∈ s then (s.equivFin ⟨p,h⟩).val else 0

theorem index_lt (s : Finset α) {p : α} (hp : p ∈ s) : index s p < s.card := by
  rw [index, dite_eq_left hp]
  exact Fin.isLt _

theorem index_inj (s : Finset α) : Set.InjOn (index s) ↑s := by
  intro p hp q hq he
  rw [index, dite_eq_left (show p ∈ s from hp), index, dite_eq_left (show q ∈ s from hq)] at he
  exact congrArg Subtype.val (s.equivFin.injective (Fin.ext he))

def alphabet (L : List (α × Bool)) : Finset α := (L.map Prod.fst).toFinset

theorem mem_alphabet {L : List (α × Bool)} {p : α × Bool} (hp : p ∈ L) :
    p.1 ∈ alphabet L :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hp)

theorem alphabet_le (L : List (α × Bool)) : (alphabet L).card ≤ L.length := by
  simpa [alphabet] using List.toFinset_card_le (L.map Prod.fst)

theorem alphabet_image (L : List (α × Bool)) (f : α → β) :
    (alphabet L).image f = (L.map (fun p => f p.1)).toFinset := by
  ext y
  simp [alphabet, Finset.mem_image, List.mem_map]

def coded (L : List (α × Bool)) : Letters :=
  L.map (fun p => (index (alphabet L) p.1,p.2))

variable {T : Type u} [Group T]

omit [Group T] in
theorem coded_reduced {L : List ((ℕ × T) × Bool)}
    (h : IsReduced (L.map (fun p => (p.1.1,p.2)))) : IsReduced (coded L) := by
  unfold FreeGroup.IsReduced coded
  rw [List.isChain_map]
  unfold FreeGroup.IsReduced at h
  rw [List.isChain_map] at h
  apply h.imp_of_mem_imp
  intro a b ha hb hab e
  exact hab (congrArg (fun p : ℕ × T => p.1) (index_inj (alphabet L) (mem_alphabet ha) (mem_alphabet hb) e))

theorem coded_shorter {w : FreeGroup ℕ} (hw : w ≠ 1) {g : ℕ → T}
    (hs : ¬ Set.InjOn Prod.fst (alphabet (tagged g 1 w.toWord) : Set (ℕ × T))) :
    mk (coded (tagged g 1 w.toWord)) ≠ 1 ∧
    weight (mk (coded (tagged g 1 w.toWord))) < weight w := by
  let L := tagged g 1 w.toWord
  have hr : IsReduced (coded L) := coded_reduced (by simp [L, isReduced_toWord])
  have he : (mk (coded L)).toWord = coded L := toWord_mk.trans hr.reduce_eq
  have hl : (coded L).length = w.toWord.length := by simp [coded,L]
  constructor
  · change mk (coded L) ≠ 1
    intro e
    have hd : (coded L).length = 0 := by rw [← he, e, toWord_one, List.length_nil]
    rw [hl] at hd
    exact hw (toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp hd))
  change weight (mk (coded L)) < _
  have hi : ((coded L).map Prod.fst).toFinset.card = (alphabet L).card := by
    rw [← Finset.card_image_iff.mpr (index_inj (alphabet L)), alphabet_image]
    simp [coded,Function.comp_def]
  have hp : (w.toWord.map Prod.fst).toFinset.card < (alphabet L).card := by
    have eq : (alphabet L).image Prod.fst = (w.toWord.map Prod.fst).toFinset := by
      rw [alphabet_image]
      simp [L]
    rw [← eq]
    exact lt_of_le_of_ne Finset.card_image_le (fun he => hs (Finset.card_image_iff.mp he))
  have hf : (alphabet L).card ≤ w.toWord.length := by simpa [L] using alphabet_le L
  unfold weight
  rw [he, hl, hi]
  omega

end K855.Word
