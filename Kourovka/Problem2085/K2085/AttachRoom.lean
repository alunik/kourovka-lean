import K2085.AttachBase
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Attach

variable {α Q J U I : Type} {w : Word α} {N : ℕ} [Fintype J]

/-- The tracks which could be cut in a copy with attachment tail q. -/
def cuts (R : AttachRegular w N Q J) (q : Q) : Finset J :=
  Finset.univ.image fun i : Phase w => R.tr (StateAt w R.p q i)

/-- Each ordinary track contains a piece in some copy of the regular cover.
The label map in that copy can identify only tracks through its attachment edge. -/
structure Pieces (R : AttachRegular w N Q J) (q : Q) (U I : Type) extends Window w U where
  tr : U × Phase w → Option I
  ordinary : ∀ s, live s ↔ tr s ≠ none
  onto : ∀ a : I, ∃ s, tr s = some a
  orbit : ∀ s t, live s → (tr s = tr t ↔ ∃ n : ℕ, (adv w p ^ n) s = t)
  piece : ∀ a : I, ∃ (lab : J → I) (u : Q → U) (j : J), lab j = a ∧
    (∀ b c, b ∉ cuts R q → lab b = lab c → b = c) ∧
    ∀ r : Q, r ≠ q → ∀ i : Phase w,
      tr (StateAt w p (u r) i) = some (lab (R.tr (StateAt w R.p r i)))

def bound (w : Word α) := w.length * (w.length + (4 * w.length + 4)) + 2

/-- In one fixed copy, a forbidden ordinary track can account for at most one
intact track. Counting just in this copy avoids a bound on the total number
of pieces in each ordinary track. -/
theorem few_bad (R : AttachRegular w N Q J) (q : Q) (lab : J → I)
    (hinj : ∀ b c, b ∉ cuts R q → lab b = lab c → b = c)
    (S : Finset I) (hS : S.card ≤ 4 * w.length + 4) :
    ∃ B : Finset J, B.card ≤ w.length + (4 * w.length + 4) ∧
      ∀ b, b ∉ B → b ∉ cuts R q ∧ lab b ∉ S := by
  let T := Finset.univ.filter fun b => b ∉ cuts R q ∧ lab b ∈ S
  have hT : T.card ≤ S.card := by
    have h : Set.InjOn lab ↑T := by
      intro b hb c _ hbc
      exact hinj b c (Finset.mem_filter.mp hb).2.1 hbc
    rw [← Finset.card_image_iff.mpr h]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hb).2.2
  have hc : (cuts R q).card ≤ w.length :=
    Finset.card_image_le.trans (by simp [Phase])
  refine ⟨cuts R q ∪ T, (Finset.card_union_le _ _).trans
    (Nat.add_le_add hc (hT.trans hS)), ?_⟩
  intro b hb
  have hb' : b ∉ cuts R q := fun h => hb (Finset.mem_union_left _ h)
  exact ⟨hb', fun h => hb (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb', h⟩))⟩

/-- A bad candidate is determined either by hitting q or by the pair
(other occurrence, forbidden regular track) which it hits. -/
theorem choose_tail (R : AttachRegular w (bound w) Q J) (q : Q)
    {x : α} (i : AtGen w x) (f : Fin (bound w) ↪ Q)
    (hf : ∀ j : AtGen w x, j ≠ i →
      Function.Injective (fun k => R.tr (StateAt w R.p (f k) j.val)))
    (B : Finset J) (hb : B.card ≤ w.length + (4 * w.length + 4)) :
    ∃ k, f k ≠ q ∧ ∀ j : AtGen w x, j ≠ i →
      R.tr (StateAt w R.p (f k) j.val) ∉ B := by
  by_contra h
  let bad : Fin (bound w) → Option (AtGen w x × ↥B) → Prop
    | k, none => f k = q
    | k, some (j,b) => j ≠ i ∧ R.tr (StateAt w R.p (f k) j.val) = b.val
  have ex : ∀ k, ∃ t, bad k t := by
    intro k
    by_cases hk : f k = q
    · exact ⟨none, hk⟩
    by_contra hn
    exact h ⟨k, hk, fun j hj hj' =>
      hn ⟨some (j, ⟨_, hj'⟩), hj, rfl⟩⟩
  choose g hg using ex
  have inj : Function.Injective g := by
    intro k l he
    have hk := hg k
    have hl := hg l
    rw [he] at hk
    cases ht : g l with
    | none =>
      rw [ht] at hk hl
      exact f.injective (Eq.trans hk (Eq.symm hl))
    | some v =>
      rw [ht] at hk hl
      obtain ⟨j,b⟩ := v
      exact hf j hk.1 (hk.2.trans hl.2.symm)
  have hle := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin, Fintype.card_option, Fintype.card_prod, Fintype.card_coe] at hle
  have ha : Fintype.card (AtGen w x) ≤ w.length :=
    (Fintype.card_le_of_injective (fun j : AtGen w x => j.val) Subtype.val_injective).trans
      (by simp [Phase])
  have hmul := Nat.mul_le_mul ha hb
  unfold bound at hle
  omega

/-- Choose an attachment-free edge with the required support. -/
def Pieces.finish {R : AttachRegular w (bound w) Q J} {q : Q} [Fintype I]
    (Y : Pieces R q U I) (ho : Odd (Fintype.card I)) : Rich w U I where
  toWindow := Y.toWindow
  tr := Y.tr
  ordinary := Y.ordinary
  onto := Y.onto
  orbit := Y.orbit
  odd := ho
  room := by
    obtain ⟨x,i,hm⟩ := R.many
    refine ⟨x,i,?_⟩
    intro a S ha hs
    obtain ⟨lab,u,b,hb,hinj,htr⟩ := Y.piece a
    obtain ⟨B,hB,hgood⟩ := few_bad R q lab hinj S hs
    obtain ⟨f,hf,hf'⟩ := hm b
    obtain ⟨k,hk,havoid⟩ := choose_tail R q i f hf' B hB
    let t (j : AtGen w x) := R.tr (StateAt w R.p (f k) j.val)
    have hi : lab (t i) = a := (congrArg lab (hf k)).trans hb
    have inj : Function.Injective (fun j => lab (t j)) := by
      intro j l h
      apply R.sep x (f k)
      by_cases hj : j = i
      · by_cases hl : l = i
        · rw [hj,hl]
        exact (hinj (t l) (t j) (hgood _ (havoid l hl)).1 h.symm).symm
      exact hinj (t j) (t l) (hgood _ (havoid j hj)).1 h
    refine ⟨u (f k), ⟨_,inj⟩, hi, ?_, fun j => htr _ hk j.val⟩
    intro j
    by_cases hj : j = i
    · subst j
      change lab (t i) ∉ S
      rwa [hi]
    exact (hgood _ (havoid j hj)).2

end K2085.Attach
