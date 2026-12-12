import K1252.FiberRebase

/-!
With at most two generators and two independent loops, one can choose a
tree whose complementary loops are isolated and whose other complementary
edges have no parallel pair.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

def AtMostTwo (α : Type) := ∀ a b c : α, a ≠ b → a ≠ c → b = c

theorem AtMostTwo.of_card {α : Type} [Finite α] (h : Nat.card α ≤ 2) : AtMostTwo α := by
  classical
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  intro a b c ab ac
  by_contra bc
  have hh := (Finset.card_le_univ ({a,b,c} : Finset α)).trans h
  simp [Finset.card_insert_of_notMem,ab,ac,bc] at hh

theorem AtMostTwo.of_ncard {α : Type} {s : Set α} (hs : s.Finite) (h : s.ncard ≤ 2) :
    AtMostTwo s := by
  let := hs.to_subtype
  apply AtMostTwo.of_card
  rw [Nat.card_coe_set_eq]
  exact h

theorem AtMostTwo.transfer {α β : Type} (h : AtMostTwo α) (e : α ≃ β) : AtMostTwo β := by
  intro a b c hab hac
  apply e.symm.injective
  exact h _ _ _ (fun f => hab (e.symm.injective f)) (fun f => hac (e.symm.injective f))

variable {D ι : Type} [LinearOrder D] {X : ι → Perm D} {p v u : D} {e f : D × ι}

theorem Joins.swap (he : Joins X v u e) : Joins X u v e := Or.symm he

theorem Joins.not_loop (he : Joins X v u e) (ne : v ≠ u) : e.1 ≠ dst X e := by
  rcases he with ⟨a,b⟩ | ⟨a,b⟩ <;> grind

theorem Joins.same (he : Joins X v u e) (hf : Joins X v u f)
    (same : e.2 = f.2) : e = f := by
  refine Prod.ext ?_ same
  unfold Joins dst at he hf
  rw [same] at he
  rcases le_total e.1 f.1 with a | a
  · have b := (act_le (g := X f.2)).mpr a
    grind
  · have b := (act_le (g := X f.2)).mpr a
    grind

theorem Joins.no_fixed (he : Joins X v u e) (hne : v ≠ u) :
    act v (X e.2) ≠ v := by
  intro h
  rcases he with ⟨a,b⟩ | ⟨a,b⟩
  · apply hne
    rw [← b, dst, a, h]
  · have hi : e.1 = v := (X e.2).unop.injective (b.trans h.symm)
    exact hne (hi.symm.trans a)

theorem Joins.other {x y : D} (he : Joins X v u e) (he' : Joins X x y e)
    (hf : Joins X x y f) : Joins X v u f := by
  unfold Joins at *
  grind

namespace Tree
variable (R : Tree X p)

open Classical in
def mark (i : ι) : FreeGroup ι →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => Multiplicative.ofAdd (if i = j then 1 else 0))

theorem tree_marker (he : Joins X v u e) (ht : R.OnTree e) (i : ι) :
    mark i (R.rep v) = mark i (R.rep u) ↔ i ≠ e.2 := by
  classical
  have h : mark i (R.rep e.1) * mark i (FreeGroup.of e.2) = mark i (R.rep (dst X e)) := by
    rw [← map_mul]
    exact congrArg (mark i) ht
  have k : mark i (R.rep e.1) = mark i (R.rep (dst X e)) ↔ i ≠ e.2 := by
    rw [← h, eq_comm, mul_eq_left]
    simp [mark]
  rcases he with ⟨a,b⟩ | ⟨a,b⟩
  · rwa [a,b] at k
  · rw [eq_comm]; rwa [a,b] at k

theorem loop_off (he : e.1 = dst X e) : ¬R.OnTree e := by
  intro ht
  have h : Joins X e.1 e.1 e := Or.inl ⟨rfl,he.symm⟩
  exact (R.tree_marker h ht e.2).mp rfl rfl

theorem parallel_off (he : Joins X v u e) (hf : Joins X v u f) (neq : e ≠ f) :
    ¬R.OnTree e ∨ ¬R.OnTree f := by
  by_cases a : R.OnTree e
  · refine Or.inr (fun b => ?_)
    have j := (R.tree_marker hf b e.2).mpr (fun eq => neq (he.same hf eq))
    exact (R.tree_marker he a e.2).mp j rfl
  · exact Or.inl a

def NoParallel := ∀ (v u : D) (e f : D × ι), v ≠ u → Joins X v u e → Joins X v u f →
  ¬R.OnTree e → ¬R.OnTree f → e = f

def LoopsIsolated := ∀ (v u : D) (e f : D × ι), e.1 = v → dst X e = v →
  Joins X v u f → ¬R.OnTree f → e = f

theorem off_eq (h : AtMostTwo R.Basis) {a b c : D × ι}
    (ha : ¬R.OnTree a) (hb : ¬R.OnTree b) (hc : ¬R.OnTree c) (ab : a ≠ b) :
    c = a ∨ c = b := by
  by_cases ac : a = c
  · exact Or.inl ac.symm
  · have he := h ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
      (fun eq => ab (congrArg Subtype.val eq)) (fun eq => ac (congrArg Subtype.val eq))
    exact Or.inr (congrArg Subtype.val he.symm)

theorem centered_unique (hi : AtMostTwo ι)
    (he : Joins X v u e) (hf : Joins X v u f) (ne : v ≠ u)
    (ae : ¬(R.centered v).OnTree e) (af : ¬(R.centered v).OnTree f) : e = f := by
  obtain ⟨g,hg,hj⟩ := R.centered_neighbor v he ne.symm
  exact he.same hf (hi g.2 e.2 f.2 (fun eq => ae ((hj.same he eq) ▸ hg))
    (fun eq => af ((hj.same hf eq) ▸ hg)))

theorem centered_noParallel (hi : AtMostTwo ι) (hr : AtMostTwo R.Basis)
    (he : Joins X v u e) (hf : Joins X v u f) (ne : v ≠ u) (ef : e ≠ f)
    (ae : ¬R.OnTree e) (af : ¬R.OnTree f) : (R.centered v).NoParallel := by
  intro x y g k _ jg jk ag ak
  by_contra gk
  have joins : ∀ l, Joins X x y l → Joins X v u l := by
    intro l jl
    rcases R.parallel_off jg jk gk with b | b
    · rcases R.off_eq hr ae af b ef with eq | eq
      · subst g; exact he.other jg jl
      · subst g; exact hf.other jg jl
    · rcases R.off_eq hr ae af b ef with eq | eq
      · subst k; exact he.other jk jl
      · subst k; exact hf.other jk jl
  exact gk (R.centered_unique hi (joins g jg) (joins k jk) ne ag ak)

theorem noParallel_of_loop (h : AtMostTwo R.Basis) (he : e.1 = dst X e) : R.NoParallel := by
  intro x y a b xy ja jb ha hb
  by_contra ab
  rcases R.off_eq h ha hb (R.loop_off he) ab with eq | eq
  · subst a; exact ja.not_loop xy he
  · subst b; exact jb.not_loop xy he

theorem centered_incident (hi : AtMostTwo ι) (a : e.1 = v) (b : dst X e = v)
    (hf : Joins X v u f) (ne : v ≠ u) : (R.centered v).OnTree f := by
  obtain ⟨g,hg,hj⟩ := R.centered_neighbor v hf ne.symm
  have fixed : act v (X e.2) = v := by unfold dst at b; rwa [a] at b
  have neq1 : e.2 ≠ f.2 := fun eq => hf.no_fixed ne (eq ▸ fixed)
  have neq2 : e.2 ≠ g.2 := fun eq => hj.no_fixed ne (eq ▸ fixed)
  rwa [hf.same hj (hi _ _ _ neq1 neq2)]

theorem loop_unique (hi : AtMostTwo ι) (hn : ∀ v, ∃ i, act v (X i) ≠ v)
    (a : e.1 = v) (b : dst X e = v) (hf : Joins X v v f) : e = f := by
  obtain ⟨i,hni⟩ := hn v
  have fixed : act v (X e.2) = v := by unfold dst at b; rwa [a] at b
  have fixed' : act v (X f.2) = v := by
    rcases hf with ⟨c,d⟩ | ⟨c,d⟩ <;> unfold dst at d <;> rwa [c] at d
  have ei : i ≠ e.2 := fun eq => hni (eq.symm ▸ fixed)
  have fi : i ≠ f.2 := fun eq => hni (eq.symm ▸ fixed')
  exact Joins.same (Or.inl ⟨a,b⟩) hf (hi _ _ _ ei fi)

theorem exists_separated (hi : AtMostTwo ι) (hr : AtMostTwo R.Basis)
    (hn : ∀ v, ∃ i, act v (X i) ≠ v) :
    ∃ U : Tree X p, U.NoParallel ∧ U.LoopsIsolated := by
  by_cases hl : ∃ e : D × ι, e.1 = dst X e
  · obtain ⟨e,he⟩ := hl
    obtain ⟨z⟩ := R.basisEquiv (R.centered e.1)
    have hu := hr.transfer z
    refine ⟨R.centered e.1, noParallel_of_loop _ hu he, ?_⟩
    intro v u f g a b hj hg
    by_cases ne : v = u
    · subst u
      exact loop_unique hi hn a b hj
    by_cases hv : v = e.1
    · rw [hv] at hj ne
      exact (hg (R.centered_incident hi rfl he.symm hj ne)).elim
    have ef : e ≠ f := fun h => hv (a.symm.trans (congrArg Prod.fst h.symm))
    have fl : f.1 = dst X f := a.trans b.symm
    rcases (R.centered e.1).off_eq hu (loop_off _ he) (loop_off _ fl) hg ef with eq | eq
    · subst g; exact (hj.not_loop ne he).elim
    · subst g; exact (hj.not_loop ne fl).elim
  · have hl' : ∀ U : Tree X p, U.LoopsIsolated := by
      intro U q y a b eq he _ _
      exact (hl ⟨a,eq.trans he.symm⟩).elim
    by_cases hp : R.NoParallel
    · exact ⟨R,hp,hl' R⟩
    unfold NoParallel at hp
    push Not at hp
    obtain ⟨v,u,e,f,ne,he,hf,ae,af,ef⟩ := hp
    exact ⟨R.centered v, R.centered_noParallel hi hr he hf ne ef ae af, hl' _⟩

end Tree
end K1252.Fiber
