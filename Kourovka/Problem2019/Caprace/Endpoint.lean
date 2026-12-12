import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Commensurable

/-! The two subgroups required by Caprace's question, given the strict letter inequality. -/
set_option autoImplicit false
open scoped Pointwise
namespace Caprace

abbrev F := FreeGroup Bool
def LetterBias (K : Subgroup F) : Prop :=
  ∀ g ∈ K, g ≠ 1 → (g.toWord.map Prod.fst).count false < (g.toWord.map Prod.fst).count true

/-- This uses the index of the intersection in H. Mathlib uses index zero
for infinite index, and the second argument is the ambient subgroup. -/
def Commensurated {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G, (H.map (MulAut.conj g).toMonoidHom).IsFiniteRelIndex H

theorem all_of_generators (H : Subgroup F) (h : ∀ i, FreeGroup.of i ∈ H) :
    ∀ w : F, w ∈ H := by
  intro w
  exact FreeGroup.induction_on w H.one_mem h (fun _ hx => H.inv_mem hx)
    (fun _ _ hx hy => H.mul_mem hx hy)

theorem commensurated_of_generators (H : Subgroup F)
    (h : ∀ i, FreeGroup.of i ∈ Subgroup.Commensurable.commensurator H) :
    Commensurated H := by
  intro g
  exact ((Subgroup.Commensurable.commensurator_mem_iff H g).mp
    (all_of_generators _ h g)).1

theorem transported {G : Type*} [Group G] (H : Subgroup G)
    (h : Commensurated H) (e : G ≃* G) : Commensurated (H.map e.toMonoidHom) := by
  intro g
  obtain ⟨x, rfl⟩ := e.surjective g
  have eq : (MulAut.conj (e x)).toMonoidHom.comp e.toMonoidHom =
      e.toMonoidHom.comp (MulAut.conj x).toMonoidHom := by
    ext z
    simp
  rw [Subgroup.map_map, eq, ← Subgroup.map_map]

  exact (h x).map _

theorem infinitely_many_b (H : Subgroup F) (h : FreeGroup.of true ∈ H) : Infinite H := by
  let i : ℕ → H := fun n => ⟨FreeGroup.of true ^ n, H.pow_mem h n⟩
  apply Infinite.of_injective i
  intro n m hnm
  have he := congrArg (fun z : H => (FreeGroup.toWord z.val).length) hnm
  simpa only [i, FreeGroup.toWord_of_pow, List.length_replicate] using he

def swap : F ≃* F :=
  let f := FreeGroup.map Bool.not
  have hf : Function.Involutive f := by
    intro x
    change FreeGroup.map Bool.not (FreeGroup.map Bool.not x) = x
    rw [FreeGroup.map.comp, show Bool.not ∘ Bool.not = id from
      funext (fun x => by cases x <;> rfl), FreeGroup.map.id]
  { f with invFun := f, left_inv := hf, right_inv := hf }

theorem swap_word (x : F) :
    (swap x).toWord = x.toWord.map (fun t => (!t.1, t.2)) := by
  have h : FreeGroup.IsReduced (x.toWord.map fun t => (!t.1, t.2)) := by
    suffices ∀ l : List (Bool × Bool), FreeGroup.IsReduced l →
        FreeGroup.IsReduced (l.map (fun t => (!t.1, t.2))) from
      this _ FreeGroup.isReduced_toWord
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      cases l with
      | nil => simp
      | cons z zs =>
        rw [FreeGroup.isReduced_cons_cons, List.map_cons, List.map_cons,
          FreeGroup.isReduced_cons_cons]
        exact fun hh => ⟨fun he => hh.1 (by simpa using he), ih hh.2⟩
  change (FreeGroup.map Bool.not x).toWord = _
  have e := FreeGroup.map.mk (f := Bool.not) (L := x.toWord)
  rw [FreeGroup.mk_toWord] at e
  rw [e, FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_iff_reduce_eq.mp h

theorem swap_count (x : F) (i : Bool) :
    ((swap x).toWord.map Prod.fst).count i = (x.toWord.map Prod.fst).count (!i) := by
  rw [swap_word]
  generalize x.toWord = l
  induction l with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨b, s⟩
    cases i <;> cases b <;> simp_all

theorem disjoint_swap (K : Subgroup F) (hb : LetterBias K) :
    K ⊓ K.map swap.toMonoidHom = ⊥ := by
  apply le_bot_iff.mp
  intro g hg
  obtain ⟨hK, x, hx, rfl⟩ := hg
  change swap x = 1
  by_contra h
  have hx1 : x ≠ 1 := fun he => h (he ▸ map_one swap)
  have ht := hb (swap x) hK h
  rw [swap_count, swap_count] at ht
  exact (Nat.lt_asymm (hb x hx hx1)) ht

theorem pair_of_bias (K : Subgroup F) (h : Commensurated K)
    (hinf : Infinite K) (hb : LetterBias K) :
    ∃ A B : Subgroup (FreeGroup Bool), Infinite A ∧ Infinite B ∧
      Commensurated A ∧ Commensurated B ∧ A ⊓ B = ⊥ := by
  refine ⟨K, K.map swap.toMonoidHom, hinf, ?_, h, transported K h swap, disjoint_swap K hb⟩
  exact Infinite.of_injective (K.equivMapOfInjective swap.toMonoidHom swap.injective)
    (K.equivMapOfInjective swap.toMonoidHom swap.injective).injective

end Caprace
#print axioms Caprace.pair_of_bias
