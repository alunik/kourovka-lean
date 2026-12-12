import ProdMin.Reduction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Push

noncomputable section
namespace ProdMin

private theorem unmap {α β : Type} (f : α → β) (w : List β)
    (h : ∀ x ∈ w, x ∈ Set.range f) : ∃ v, List.map f v = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨i, rfl⟩ := h x (List.mem_cons_self ..)
    obtain ⟨v, rfl⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨i :: v, rfl⟩

theorem Alphabet.uniform (A : Alphabet) {P : Type} [Countable P] (W : P → A.I → Prop)
    (hw : ∀ x, ∃ p, W p x) (hm : ∀ p x y, x ≤ y → W p y → W p x) :
    ∃ p, ∀ x, W p x := by
  classical
  by_contra! h
  choose b hb using h
  obtain ⟨x, hx⟩ := A.bound _ (Set.countable_range b)
  obtain ⟨p, hp⟩ := hw x
  exact hb p (hm p _ _ (hx _ (Set.mem_range_self p)).le hp)

namespace Groups

variable {A : Alphabet} {R : Reduction A} (D : Groups A R)

def letters (n : ℕ) (a : D.N n) : Finset A.I :=
  (D.view n a).biUnion List.toFinset

theorem mem_letters {n : ℕ} {a : D.N n} {w : List A.I} (hw : w ∈ D.view n a)
    {i : A.I} (hi : i ∈ w) : i ∈ D.letters n a :=
  Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hi⟩

def Blocks (n : ℕ) (B : Set (D.N n)) {m : ℕ} (u : List (Fin m)) : Set (Fin m → A.I) :=
  {f | ∃ a ∈ B, u.map f ∈ D.view n a ∧
    (∀ w ∈ D.view n a, u.length ≤ w.length) ∧
    ∀ w ∈ D.view n a, ∀ i ∈ w, i ∈ Set.range f}

theorem blocks_exist (n : ℕ) (B : Set (D.N n))
    (hb : ∀ i, ∃ a ∈ B, a ≠ 1 ∧ a ≠ D.z n ∧ a ∈ D.H n i) :
    ∃ m, ∃ u : List (Fin m), ∀ x : A.I, ∃ f ∈ D.Blocks n B u, StrictMono f ∧ ∀ i, x < f i := by
  classical
  let W (p : Σ m : ℕ, List (Fin m)) (x : A.I) :=
    ∃ f ∈ D.Blocks n B p.2, StrictMono f ∧ ∀ i, x < f i
  have hw : ∀ x, ∃ p, W p x := by
    intro x
    obtain ⟨a, ha, h1, hz, hH⟩ := hb x
    obtain ⟨w, hw, hmin⟩ :=
      Finset.exists_min_image (D.view n a) List.length (D.nonempty n a h1 hz)
    let s := D.letters n a
    let e : Fin s.card ↪o A.I := s.orderEmbOfFin rfl
    have mem : ∀ r ∈ D.view n a, ∀ i ∈ r, i ∈ Set.range e := by
      intro r hr i hi
      rw [show Set.range e = (s : Set A.I) from s.range_orderEmbOfFin rfl]
      exact D.mem_letters hr hi
    obtain ⟨p, hp⟩ := unmap e w (mem w hw)
    have he : p.length = w.length := by rw [← hp, List.length_map]
    refine ⟨⟨s.card, p⟩, e, ⟨a, ha, hp.symm ▸ hw, ?_, mem⟩, e.strictMono, ?_⟩
    · intro r hr
      exact he.trans_le (hmin r hr)
    · intro i
      have h : e i ∈ D.letters n a := s.orderEmbOfFin_mem rfl i
      obtain ⟨r, hr, hi⟩ := Finset.mem_biUnion.mp h
      exact D.above n x a hH r hr _ (List.mem_toFinset.mp hi)
  obtain ⟨⟨m, p⟩, h⟩ := A.uniform W hw (by
    rintro p x y hxy ⟨f,hf,hm,hi⟩
    exact ⟨f,hf,hm,fun i => hxy.trans_lt (hi i)⟩)
  exact ⟨m, p, h⟩

end Groups
end ProdMin
