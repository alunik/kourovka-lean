import K2180.GenericTrace
import K2180.Ports

/-! The binary bridge applies to the simultaneous actual port substitution,
with all the occurrences of a single parameter counted together. -/

noncomputable section
namespace K2180.Generic
open Set Topology Filter Function Ports
open scoped Classical

variable {α ι κ : Type}
def openChart (e : Recursion.Chart) : Chart :=
  IsOpenEmbedding.toOpenPartialHomeomorph e (by
    refine ⟨?_,e.open_range⟩
    rcases e.sign with h | h
    · exact h.isEmbedding_of_ordConnected e.convex
    · exact h.dual_left.isEmbedding_of_ordConnected e.convex)

lemma openChart_apply (e : Recursion.Chart) (x : ℝ) : openChart e x = e x := rfl
lemma openChart_source (e : Recursion.Chart) (x : ℝ) : x ∈ (openChart e).source := mem_univ _

abbrev Labels (α κ : Type) := (κ ⊕ Unit) ⊕ (α ⊕ α)

def portSystem (C : κ → Chart) (B : Copies α ι) (a : Line) : Labels α κ → Chart
  | .inl (.inl c) => C c
  | .inl (.inr _) => a.toHomeomorph.toOpenPartialHomeomorph
  | .inr (.inl j) => openChart (B.input j)
  | .inr (.inr j) => openChart (B.output j)

def AtCall (B : Copies α ι) (i : ι) (x y : ℝ) : Prop :=
  ∃ j, B.place j = i ∧ B.input j x = y

def weight (B : Copies α ι) (i : ι) (x y : ℝ) : ℤ :=
  if AtCall B i x y then 1 else 0

def assigned (f : Env ι) : ι → Line := fun i => Param.iso (f i)

variable {B : Copies α ι} {a : Line} {p : ι → Line}

theorem atCall_iff (B : Copies α ι) (i : ι) (x y : ℝ) (j : α) :
    AtCall B i x (B.input j y) ↔ B.place j = i ∧ y = x := by
  constructor
  · rintro ⟨k,hk,he⟩
    have : k = j := B.ins he
    subst k
    exact ⟨hk,((B.input j).inj he).symm⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨j,hi,rfl⟩

theorem modified_passage (C : κ → Chart) (h : Carries B a p)
    (f : Env ι) (i : ι) (x y : ℝ) :
    Passage (portSystem C B a) f i x y (modify B a p (assigned f) y) (weight B i x y) := by
  by_cases hy : Recursion.Hit B.input y
  · obtain ⟨j,z,rfl⟩ := hy
    rw [h.changed,weight,atCall_iff]
    have din : Passage (portSystem C B a) f i x z (B.input j z) 0 :=
      Passage.fixed (C := portSystem C B a) (.inr (.inl j)) (y := z) (openChart_source (B.input j) z)
    have dout : Passage (portSystem C B a) f i x (assigned f (B.place j) z)
        (B.output j (assigned f (B.place j) z)) 0 :=
      Passage.fixed (C := portSystem C B a) (.inr (.inr j))
        (y := assigned f (B.place j) z) (openChart_source (B.output j) _)
    by_cases hc : B.place j = i ∧ z = x <;>
      simpa only [neg_zero,zero_add,add_zero,ite_eq_left,ite_eq_right,hc] using
        ((din.rev.join (.vary (B.place j) z)).join dout)
  · have hn : ¬ AtCall B i x y := fun ⟨j,_,he⟩ => hy ⟨j,x,he⟩
    rw [h.off _ hy, weight, ite_eq_right hn]
    exact Passage.fixed (C := portSystem C B a) (.inl (.inr ())) (y := y) (mem_univ _)

theorem modified_passage_inv (C : κ → Chart) (h : Carries B a p)
    (f : Env ι) (i : ι) (x y : ℝ) :
    Passage (portSystem C B a) f i x y ((modify B a p (assigned f)).symm y)
      (-weight B i x ((modify B a p (assigned f)).symm y)) := by
  simpa only [OrderIso.apply_symm_apply] using
    (modified_passage C h f i x ((modify B a p (assigned f)).symm y)).rev

theorem modified_height (C : κ → Chart) (h : Carries B a p)
    (f : Env ι) (i : ι) (x y : ℝ) (hg : Regular (portSystem C B a) f x) :
    height (portSystem C B a) f i x (modify B a p (assigned f) y) -
      height (portSystem C B a) f i x y = weight B i x y :=
  ((modified_passage C h f i x y).count hg).symm

end K2180.Generic
