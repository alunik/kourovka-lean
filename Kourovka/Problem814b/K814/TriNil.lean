import K814.Polynomial
import K814.Closed
import K814.Differences

namespace K814
open Difference

variable {H X J : Type} [Group H]

/-- The functions annihilated by some length of iterated differences form
an algebra, so they contain any polynomial in such functions. -/
theorem Pol.bound (ρ : H →* Equiv.Perm X) {v : J → X → ℚ} {f : X → ℚ}
    (hp : Pol v f) (hv : ∀ j, ∃ k, Bound ρ k (v j)) : ∃ k, Bound ρ k f := by
  induction hp with
  | const c => exact ⟨1, Difference.const ρ c⟩
  | var j => exact hv j
  | add _ _ ih jh =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨max k m, (hk.mono (le_max_left _ _)).add (hm.mono (le_max_right _ _))⟩
  | mul _ _ ih jh =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨k+m, hk.mul hm⟩

private theorem finite_bounds (ρ : H →* Equiv.Perm X) (F : J → X → ℚ)
    (S : Set J) (hs : S.Finite) (h : ∀ a ∈ S, ∃ k, Bound ρ k (F a)) :
    ∃ k, ∀ a ∈ S, Bound ρ k (F a) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨k,hk⟩ := h a (Set.mem_insert _ _)
    obtain ⟨m,hm⟩ := ih (fun b hb => h b (Set.mem_insert_of_mem _ hb))
    refine ⟨max k m, ?_⟩
    rw [Set.forall_mem_insert]
    exact ⟨hk.mono (le_max_left _ _), fun b hb => (hm b hb).mono (le_max_right _ _)⟩

/-- Starting with the fixed tail, extend a common bound down one coordinate
at a time. Only the finitely many generating permutations need to be
tested for the first differences at the new coordinate. -/
theorem tri_bounds {n : ℕ} [Group.FG H] (ρ : H →* Equiv.Perm Vec)
    (h : ∀ a : H, Tri (ρ a) n) :
    ∃ k, ∀ i : ℕ, Bound ρ k (fun x : Vec => x i) := by
  obtain ⟨S,gen,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  let p (i : ℕ) (x : Vec) := x i
  have next (i : ℕ) (hi : ∀ j, i < j → ∃ k, Bound ρ k (p j)) :
      ∃ k, Bound ρ k (p i) := by
    have hp (a : H) : ∃ k, Bound ρ k (diff ρ a (p i)) :=
      ((h a).1 i).bound ρ (fun j => hi j.val j.property)
    obtain ⟨k,hk⟩ := finite_bounds ρ (fun a => diff ρ a (p i)) S hs (fun a _ => hp a)
    exact ⟨k+1, from_generators ρ S gen hk⟩
  have down (m : ℕ) : ∃ k, ∀ i : ℕ, n+1 ≤ i+m → Bound ρ k (p i) := by
    induction m with
    | zero =>
      refine ⟨1, ?_⟩
      intro i hi a
      change diff ρ a (p i) = 0
      funext x
      exact sub_eq_zero.mpr ((h a).2 i hi x)
    | succ m ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := next (n-m) (fun j hj => ⟨k, hk j (by omega)⟩)
      refine ⟨max k l, ?_⟩
      intro i hi
      by_cases e : i = n-m
      · rw [e]
        exact hl.mono (le_max_right _ _)
      · exact (hk i (by omega)).mono (le_max_left _ _)
  obtain ⟨k,hk⟩ := down (n+1)
  exact ⟨k, fun i => hk i (by omega)⟩

theorem tri_fg {n : ℕ} [Group.FG H] (ρ : H →* Equiv.Perm Vec)
    (inj : Function.Injective ρ) (h : ∀ a : H, Tri (ρ a) n) :
    IsMulTorsionFree H ∧ Group.IsNilpotent H := by
  obtain ⟨k,hk⟩ := tri_bounds ρ h
  constructor
  · apply isMulTorsionFree_iff_not_isOfFinOrder.mpr
    intro a ha ht
    obtain ⟨m,hm,he⟩ := ht.exists_pow_eq_one
    apply ha
    apply inj
    rw [map_one]
    exact Equiv.Perm.ext (fun x => funext (fun i => fixed_of_pow ρ hm he (hk i) x))
  · refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨k, eq_bot_iff.mpr ?_⟩
    intro a ha
    apply Subgroup.mem_bot.mpr
    apply inj
    rw [map_one]
    exact Equiv.Perm.ext (fun x => funext (fun i => fixed ρ ha (hk i) x))

/-- Triangular rational polynomial permutations supported on an initial
segment form a torsion-free locally nilpotent group. -/
theorem tri_ln {n : ℕ} (G : Subgroup (Equiv.Perm Vec)) (h : ∀ g : G, Tri g.val n) : LN G := by
  have fg (B : Subgroup G) (hb : B.FG) : IsMulTorsionFree B ∧ Group.IsNilpotent B := by
    let : Group.FG B := hb
    exact tri_fg (G.subtype.comp B.subtype) (G.subtype_injective.comp B.subtype_injective)
      (fun a => h a.val)
  refine ⟨isMulTorsionFree_iff_not_isOfFinOrder.mpr ?_, fun B hb => (fg B hb).2⟩
  intro a ha ht
  obtain ⟨m,hm,he⟩ := ht.exists_pow_eq_one
  let B := Subgroup.closure ({a} : Set G)
  have hb : B.FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_singleton _⟩
  let : IsMulTorsionFree B := (fg B hb).1
  let b : B := ⟨a, Subgroup.subset_closure (Set.mem_singleton _)⟩
  have he' : b^m = 1 := Subtype.ext he
  exact ha (congrArg Subtype.val ((pow_eq_one_iff_left hm.ne').mp he'))

end K814
