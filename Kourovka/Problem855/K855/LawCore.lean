import K855.Base

noncomputable section
namespace K855
universe u v
open scoped Classical
def Law (A : Cls.{u}) (w : FreeGroup ℕ) : Prop :=
  ∀ (G : Type u) [Group G], A G → ∀ f : ℕ → G, FreeGroup.lift f w = 1

def Small (A : Cls.{u}) : Prop :=
  ∃ w : FreeGroup ℕ, w ≠ 1 ∧ Law A w

def weight (w : FreeGroup ℕ) : ℕ :=
  w.toWord.length ^ 2 + (w.toWord.length - (w.toWord.map Prod.fst).toFinset.card)

def grade (A : Cls.{u}) : ℕ :=
  sInf {n | ∃ w : FreeGroup ℕ, w ≠ 1 ∧ Law A w ∧ weight w = n}

theorem grade_le {A : Cls.{u}} {w : FreeGroup ℕ} (hw : w ≠ 1) (h : Law A w) :
    grade A ≤ weight w :=
  Nat.sInf_le (s := {n | ∃ w : FreeGroup ℕ, w ≠ 1 ∧ Law A w ∧ weight w = n})
    ⟨w, hw, h, rfl⟩

theorem grade_spec {A : Cls.{u}} (h : Small A) :
    ∃ w : FreeGroup ℕ, w ≠ 1 ∧ Law A w ∧ weight w = grade A := by
  obtain ⟨w, hw, h⟩ := h
  exact Nat.sInf_mem (s := {n | ∃ w : FreeGroup ℕ, w ≠ 1 ∧ Law A w ∧ weight w = n})
    ⟨weight w, w, hw, h, rfl⟩

namespace Word
open FreeGroup
abbrev Ltr := ℕ × Bool
abbrev Letters := List Ltr

theorem lift_comp {α : Type*} {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) (g : α → G) (w : FreeGroup α) :
    φ (lift g w) = lift (fun i => φ (g i)) w := by
  change (φ.comp (lift g)) w = _
  exact lift_unique _ (fun i => by simp)

theorem law_map {A : Cls.{u}} {w : FreeGroup ℕ} (hw : Law A w)
    {X Y : Type u} [Group X] [Group Y] (hX : A X) (f : X →* Y) (hf : Function.Surjective f)
    (g : ℕ → Y) : lift g w = 1 := by
  choose j hj using hf
  have h : f (lift (j ∘ g) w) = 1 := by rw [hw X hX, _root_.map_one]
  rw [lift_comp, show (fun i => f ((j ∘ g) i)) = g from funext (fun i => hj (g i))] at h
  exact h

theorem law_grade_length {A : Cls.{u}} {w w' : FreeGroup ℕ} (hw : weight w = grade A)
    (hw' : w' ≠ 1) (hl : Law A w') : w.toWord.length ≤ w'.toWord.length := by
  have h := hw.trans_le (grade_le hw' hl)
  unfold weight at h
  by_contra! he
  have hs : (w'.toWord.length + 1)^2 ≤ w.toWord.length^2 := Nat.pow_le_pow_left he _
  have hsub : w'.toWord.length - (w'.toWord.map Prod.fst).toFinset.card ≤ w'.toWord.length :=
    Nat.sub_le _ _
  nlinarith

theorem short {A : Cls.{u}} {w : FreeGroup ℕ} (hw : weight w = grade A)
    {l : Letters} (hr : IsReduced l) (hne : l ≠ []) (hlt : l.length < w.toWord.length) :
    ¬ Law A (mk l) := by
  have e : (mk l).toWord = l := toWord_mk.trans hr.reduce_eq
  intro h
  have ne : mk l ≠ 1 := by intro he; simp [he] at e; exact hne e
  have := law_grade_length hw ne h
  rw [e] at this
  omega

end Word
end K855
