import IAG.Basic

set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup (of)
open Cardinal
universe u

namespace TaskSize
variable {X : Type u}

/-- A word can be represented by a finite list of signed letters. -/
theorem words (X : Type u) [Infinite X] : #(FreeGroup X) ≤ #X := by
  have hs : Function.Surjective (FreeGroup.mk (α := X)) := by
    rintro ⟨l⟩
    exact ⟨l, rfl⟩
  refine (mk_le_of_surjective hs).trans ?_
  rw [mk_list_eq_mk, mk_prod, lift_uzero, mk_bool, lift_ofNat]
  exact Cardinal.mul_le_of_le (aleph0_le_mk X) le_rfl
    ((natCast_le_aleph0 (n := 2)).trans (aleph0_le_mk X))

def code (p : Pattern X) : Finset X × Finset X × Finset (X × FreeGroup X) :=
  (p.fp.toFinset, p.fl.toFinset,
    (p.fl.image fun x => (x, p.a (of x))).toFinset)

private theorem eq_of_fin {Y : Type u} {S T : Set Y} (hs : S.Finite) (ht : T.Finite)
    (h : hs.toFinset = ht.toFinset) : S = T := by
  simpa only [hs.coe_toFinset, ht.coe_toFinset] using
    congrArg (fun s : Finset Y => (s : Set Y)) h

private theorem pattern_ext {p q : Pattern X}
    (hp : p.P = q.P) (hl : p.L = q.L) (ha : p.a = q.a) : p = q := by
  cases p
  cases q
  cases hp
  cases hl
  cases ha
  rfl

theorem code_injective : Function.Injective (code (X := X)) := by
  intro p q h
  have hp := eq_of_fin p.fp q.fp (congrArg Prod.fst h)
  have hl := eq_of_fin p.fl q.fl (congrArg (fun t => t.2.1) h)
  have hg := eq_of_fin (p.fl.image fun x => (x, p.a (of x)))
    (q.fl.image fun x => (x, q.a (of x))) (congrArg (fun t => t.2.2) h)
  apply pattern_ext hp hl
  have e : p.a.toMonoidHom = q.a.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro x
    change p.a (of x) = q.a (of x)
    by_cases hx : x ∈ p.L
    · have hm : (x, p.a (of x)) ∈ (fun y => (y, p.a (of y))) '' p.L := ⟨x, hx, rfl⟩
      rw [hg] at hm
      obtain ⟨y, _, hy⟩ := hm
      have hyx : y = x := congrArg Prod.fst hy
      subst y
      exact (congrArg Prod.snd hy).symm
    · by_cases hpx : x ∈ p.P
      · exact (p.fixP x hpx).trans (q.fixP x (hp ▸ hpx)).symm
      · have ho : x ∉ p.P ∪ p.L := fun h' => h'.elim hpx hx
        have ho' : x ∉ q.P ∪ q.L := by rwa [← hp, ← hl]
        exact (p.su.2 x ho).trans (q.su.2 x ho').symm
  exact MulEquiv.ext (fun x => DFunLike.congr_fun e x)

theorem patterns (X : Type u) [Infinite X] : #(Pattern X) ≤ #X := by
  refine (mk_le_of_injective (code_injective (X := X))).trans ?_
  simp only [mk_prod, lift_id, mk_finset_of_infinite]
  have hm := aleph0_le_mk X
  exact Cardinal.mul_le_of_le hm le_rfl
    (Cardinal.mul_le_of_le hm le_rfl (Cardinal.mul_le_of_le hm le_rfl (words X)))

def empty (X : Type u) : Pattern X where
  P := ∅
  L := ∅
  fp := Set.finite_empty
  fl := Set.finite_empty
  dis := disjoint_bot_left
  a := 1
  ia := fun _ => rfl
  su := ⟨fun _ hx => False.elim (hx.elim id id), fun _ _ => rfl⟩
  fixP := fun _ _ => rfl

end TaskSize

/-- The choice of side and the finite pattern together fit into one copy of X. -/
theorem exists_tasks (X : Type u) [Infinite X] :
    ∃ f : X → Bool × Pattern X, Function.Surjective f := by
  have h : #(Bool × Pattern X) ≤ #X := by
    rw [mk_prod, mk_bool, lift_ofNat, lift_uzero]
    exact Cardinal.mul_le_of_le (aleph0_le_mk X)
      ((natCast_le_aleph0 (n := 2)).trans (aleph0_le_mk X)) (TaskSize.patterns X)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let : Nonempty (Bool × Pattern X) := ⟨(false, TaskSize.empty X)⟩
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

end IAG
