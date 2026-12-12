import Bergman.Base
import Mathlib.Data.Set.Finite.Lattice

/-!
The private pools and the completion by unused letters are adapted from
`Tolstykh/Slots.lean` in the Kourovka 16.90 project. Here the row order must
work for every automorphism, so we fix an initial well-order first and use
larger pools to avoid all earlier forward supports.
-/

set_option autoImplicit false
noncomputable section
namespace Bergman

open Tolstykh FreeGroup Cardinal
universe u

/-- Each board cell gets a disjoint pool of fixed letters indexed by X,
with an additional letter kept outside the pool. -/
private theorem slotsPool {X : Type u} [Infinite X] (h : AutF X) (hf : LargeFix h) :
    ∃ p : (X × FreeGroup ℕ) × Option X ↪ X, ∀ t, h (of (p t)) = of (p t) := by
  have hi := aleph0_le_mk X
  have hcount : Countable (FreeGroup ℕ) := inferInstanceAs (Countable (Quot _))
  have hc : #((X × FreeGroup ℕ) × Option X) ≤ #X := by
    rw [← Cardinal.mul_def, mk_option, add_one_eq hi, mk_prod, lift_uzero]
    exact mul_le_of_le hi
      (mul_le_of_le hi le_rfl ((lift_le_aleph0.mpr mk_le_aleph0).trans hi)) le_rfl
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hc
  obtain ⟨u⟩ := hf
  exact ⟨(e.trans u).trans (Function.Embedding.subtype _), fun t => (u (e t)).property⟩

private theorem slotsEquiv {X : Type u} (P : X → Prop) (f : X → X)
    (hf : Function.Injective f) (hp : ∀ i, P (f i)) : Nonempty (X ≃ {x // P x}) :=
  Function.Embedding.antisymm
    ⟨fun i => ⟨f i, hp i⟩, fun _ _ e => hf (congrArg Subtype.val e)⟩
    (Function.Embedding.subtype P)

/-- A union of fewer than |X| finite supports is small, even for singular |X|. -/
private theorem smallSupports {X I : Type u} [Infinite X] (hi : #I < #X)
    (s : I → Finset X) : #(⋃ i, (s i : Set X)) < #X := by
  cases finite_or_infinite I
  · have hfin : (⋃ i, (s i : Set X)).Finite :=
      Set.finite_iUnion fun i => (s i).finite_toSet
    let := hfin.to_subtype
    exact mk_lt_aleph0.trans_le (aleph0_le_mk X)
  · apply (mk_iUnion_le _).trans_lt
    apply Cardinal.mul_lt_of_lt (aleph0_le_mk X) hi
    exact (ciSup_le' fun i : I => (s i).finite_toSet.countable.le_aleph0).trans_lt
      ((aleph0_le_mk I).trans_lt hi)

/-- The well-order of rows is chosen independently of h. The nonidentity
cells use fixed letters avoiding every support up to and including their row. -/
theorem slots (X : Type u) [Infinite X] :
    ∃ r : X → X → Prop, WellFounded r ∧ ∀ h : AutF X, LargeFix h →
    ∃ e : Board X ≃ X,
      (∀ i k, k ≠ 1 → h (of (e (.inl (i,k)))) = of (e (.inl (i,k)))) ∧
      (∀ b, h (of (e (.inr b))) = of (e (.inr b))) ∧
      (∀ i j k, k ≠ 1 → e (.inl (j,k)) ∈ foot (h (of (e (.inl (i,1))))) → r j i) := by
  classical
  obtain ⟨o, wf, horder⟩ := Cardinal.exists_ord_eq_type_lt X
  let := o
  let := wf
  refine ⟨(· < ·), wellFounded_lt, ?_⟩
  intro h hf
  obtain ⟨p, fixed⟩ := slotsPool h hf
  -- Letters outside all the pools form the identity column.
  let P : X → Prop := fun x => ∀ t : X × FreeGroup ℕ, ∀ n : X, p (t, some n) ≠ x
  have ha : Nonempty (X ≃ {x // P x}) := by
    refine slotsEquiv P (fun i => p ((i, 1), none)) ?_ ?_
    · intro i j e
      exact congrArg (fun t : (X × FreeGroup ℕ) × Option X => t.1.1) (p.injective e)
    · intro i t n e
      exact Option.some_ne_none n (congrArg Prod.snd (p.injective e))
  obtain ⟨a⟩ := ha
  let S (i : X) := foot (h (of (a i).val))
  let blocked (j : X) : Set X := ⋃ i : Set.Iic j, (S i.val : Set X)
  have small (j : X) : #(blocked j) < #X :=
    smallSupports (mk_Iic_lt j horder (aleph0_le_mk X)) (fun i => S i.val)
  have available (t : X × FreeGroup ℕ) : ∃ n : X, p (t, some n) ∉ blocked t.1 := by
    by_contra hn
    have hp (n : X) : p (t, some n) ∈ blocked t.1 :=
      Classical.byContradiction fun hall => hn ⟨n, hall⟩
    let g : X → blocked t.1 := fun n => ⟨p (t, some n), hp n⟩
    have hg : Function.Injective g := by
      intro n m he
      exact Option.some.inj (congrArg Prod.snd (p.injective (congrArg Subtype.val he)))
    exact (small t.1).not_ge (mk_le_of_injective hg)
  let d (t : X × FreeGroup ℕ) := (available t).choose
  let v : X × FreeGroup ℕ → X := fun t =>
    if t.2 = 1 then (a t.1).val else p (t, some (d t))
  have v1 (i : X) : v (i,1) = (a i).val := ite_eq_left rfl
  have vk (i : X) (k : FreeGroup ℕ) (hk : k ≠ 1) :
      v (i,k) = p ((i,k), some (d (i,k))) := ite_eq_right hk
  have vinj : Function.Injective v := by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    by_cases hk : k = 1
    · subst k
      rw [v1] at e
      by_cases hl : l = 1
      · subst l
        rw [v1] at e
        have hij := a.injective (Subtype.ext e)
        subst j
        rfl
      · rw [vk j l hl] at e
        exact ((a i).property _ _ e.symm).elim
    · rw [vk i k hk] at e
      by_cases hl : l = 1
      · subst l
        rw [v1] at e
        exact ((a j).property _ _ e).elim
      · rw [vk j l hl] at e
        exact congrArg Prod.fst (p.injective e)
  -- No pool of an identity cell is used, so the complement still has size |X|.
  have hb : Nonempty (X ≃ {x // x ∉ Set.range v}) := by
    refine slotsEquiv _ (fun i => p ((i,1),some i)) ?_ ?_
    · intro i j e
      exact congrArg (fun t : (X × FreeGroup ℕ) × Option X => t.1.1) (p.injective e)
    · rintro i ⟨⟨j,k⟩,e⟩
      by_cases hk : k = 1
      · subst k
        rw [v1] at e
        exact (a j).property (i,1) i e.symm
      · rw [vk j k hk] at e
        exact hk (congrArg (fun t : (X × FreeGroup ℕ) × Option X => t.1.2) (p.injective e))
  obtain ⟨b⟩ := hb
  let e : Board X ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective v vinj) b).trans (Equiv.sumCompl (fun x => x ∈ Set.range v))
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i k hk
    change h (of (v (i,k))) = of (v (i,k))
    rw [vk i k hk]
    exact fixed _
  · intro j
    change h (of (b j).val) = of (b j).val
    by_contra hn
    have hp : P (b j).val := by
      intro t n he
      apply hn
      rw [← he]
      exact fixed _
    obtain ⟨i,hi⟩ := a.surjective ⟨_, hp⟩
    exact (b j).property ⟨(i,1), by rw [v1, hi]⟩
  · intro i j k hk hx
    change v (j,k) ∈ foot (h (of (v (i,1)))) at hx
    rw [v1, vk j k hk] at hx
    apply lt_of_not_ge
    intro hij
    exact (available (j,k)).choose_spec (Set.mem_iUnion.mpr ⟨⟨i,hij⟩, hx⟩)

end Bergman
