import K814.Numbering
import K814.Peel

/-!
# Compatible finite coordinates on two series

Count nonidentity representatives below a given level. On the opposite side
count those lying below the image of an overlap element whose image on this
side lies below the given level. At a shared element this is exactly the
ordinary count on the opposite side.
-/

namespace K814
namespace Align

variable {A U V : Type} [Group A] [Group U] [Group V]

private def down (s : U → U → Prop) (S : Set U) (x : U) : Set U :=
  {u ∈ S | u ≠ 1 ∧ s u x}

private def across (s : U → U → Prop) (t : V → V → Prop)
    (i : A →* U) (j : A →* V) (T : Set V) (x : U) : Set V :=
  {v ∈ T | v ≠ 1 ∧ ∃ a : A, t v (j a) ∧ s (i a) x}

private noncomputable def weight (s : U → U → Prop) (t : V → V → Prop)
    (i : A →* U) (j : A →* V) (S : Set U) (T : Set V) (x : U) : ℕ :=
  (down s S x).ncard + (across s t i j T x).ncard

variable {s : U → U → Prop} {t : V → V → Prop}

private theorem indexing (hs : ISeries s) (ht : ISeries t)
    (i : A →* U) (j : A →* V) (hi : Function.Injective i)
    {S : Set U} {T : Set V} (hS : S.Finite) (hT : T.Finite)
    (cover : ∀ x, ∃ u ∈ S, s x u ∧ s u x) :
    Indexing s (S.ncard + T.ncard) (weight s t i j S T) := by
  have local_le {x y : U} (xy : s x y) : down s S x ⊆ down s S y :=
    fun _ h => ⟨h.1, h.2.1, hs.trans h.2.2 xy⟩
  have other_le {x y : U} (xy : s x y) :
      (across s t i j T x).ncard ≤ (across s t i j T y).ncard := by
    apply Set.ncard_le_ncard _ (hT.sep _)
    rintro v ⟨hv, h1, a, va, ax⟩
    exact ⟨hv, h1, a, va, hs.trans ax xy⟩
  have level (x y : U) : s x y ↔ weight s t i j S T x ≤ weight s t i j S T y := by
    constructor
    · intro xy
      exact Nat.add_le_add (Set.ncard_le_ncard (local_le xy) (hS.sep _)) (other_le xy)
    · intro le
      by_contra hxy
      have yx := (hs.total y x).resolve_right hxy
      obtain ⟨u, hu, xu, ux⟩ := cover x
      have nu : u ≠ 1 := by
        rintro rfl
        exact hxy (hs.trans xu (hs.bot y))
      have strict : down s S y ⊂ down s S x := by
        refine ⟨local_le yx, ?_⟩
        intro sub
        exact hxy (hs.trans xu (sub (show u ∈ down s S x from ⟨hu, nu, ux⟩)).2.2)
      exact (not_lt_of_ge le) (Nat.add_lt_add_of_lt_of_le
        (Set.ncard_lt_ncard strict (hS.sep _)) (other_le yx))
  have bot : weight s t i j S T 1 = 0 := by
    have d : down s S 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => hu.2.1 (hs.sep u hu.2.2)
    have c : across s t i j T 1 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro v ⟨_, hv, a, va, a1⟩
      have ha : a = 1 := hi ((hs.sep _ a1).trans (map_one i).symm)
      rw [ha, map_one] at va
      exact hv (ht.sep v va)
    simp [weight, d, c]
  refine ⟨level, fun x => ?_, fun x => ?_⟩
  · exact Nat.add_le_add (Set.ncard_le_ncard (fun _ h => h.1) hS)
      (Set.ncard_le_ncard (fun _ h => h.1) hT)
  · exact ⟨fun hx => hs.sep x ((level x 1).mpr (hx.trans bot.symm).le),
      fun hx => hx.symm ▸ bot⟩

private theorem shared (hs : ISeries s) (ht : ISeries t)
    (i : A →* U) (j : A →* V) (h : ∀ x y, s (i x) (i y) ↔ t (j x) (j y))
    (T : Set V) (x : A) : across s t i j T (i x) = down t T (j x) := by
  ext v
  constructor
  · rintro ⟨hv, h1, a, va, ax⟩
    exact ⟨hv, h1, ht.trans va ((h a x).mp ax)⟩
  · rintro ⟨hv, h1, vx⟩
    exact ⟨hv, h1, x, vx, hs.refl _⟩

end Align
open Align

/-- The labels need only preserve and reflect order. Gaps may remain. -/
theorem align {A U V : Type} [Group A] [Group U] [Group V]
    [Group.FG A] [Group.FG U] [Group.FG V]
    (hU : LN U) (hV : LN V) {s : U → U → Prop} {t : V → V → Prop}
    (hs : ISeries s) (ht : ISeries t)
    (i : A →* U) (j : A →* V) (hi : Function.Injective i) (hj : Function.Injective j)
    (h : ∀ x y, s (i x) (i y) ↔ t (j x) (j y)) :
    ∃ (n : ℕ) (u : U → ℕ) (v : V → ℕ),
      Indexing s n u ∧ Indexing t n v ∧ ∀ x, u (i x) = v (j x) := by
  obtain ⟨S, hS, coverS⟩ := finite_levels hU s hs
  obtain ⟨T, hT, coverT⟩ := finite_levels hV t ht
  refine ⟨S.ncard + T.ncard, weight s t i j S T, weight t s j i T S,
    indexing hs ht i j hi hS hT coverS, ?_, ?_⟩
  · rw [Nat.add_comm]
    exact indexing ht hs j i hj hT hS coverT
  · intro x
    unfold weight
    rw [shared hs ht i j h, shared ht hs j i (fun a b => (h a b).symm), Nat.add_comm]

end K814
