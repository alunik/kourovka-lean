import IAG.Step
import IAG.Match
import IAG.Size
import IAG.Approx

/-!
## Kourovka 16.91 (V. Tolstykh)

One element of the IA subgroup suffices for normal generation. In fact
the conjugators in the two-factor expression can be basis permutations.
-/

set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup
universe u

theorem simultaneous {X : Type u} [Infinite X] (h : Aut X) (hi : IA h) :
    ∃ g : Aut X, Rich g ∧ Rich (h * g) := by
  obtain ⟨task, onto⟩ := exists_tasks X
  have start : ∃ g : Aut X, stable h g ∅ :=
    ⟨1,ia_one,fun _ hx => False.elim hx,fun _ hx => False.elim hx⟩
  obtain ⟨g,hg,hits⟩ :=
    schedule vals (stable h) (progress h) (fun g x => fit h g (task x)) start
      (successor complete hi task) (takeLimit h)
  have all : ∀ i, Rich (side h i * g) := by
    intro i
    have hk : IA (side h i) := by unfold side; split <;> first | exact hi | exact ia_one
    refine ⟨hk.mul hg.1, ?_, ?_⟩
    · unfold side
      split
      · exact hg.2.2
      · rw [one_mul]; exact hg.2.1
    intro p E he
    obtain ⟨x,hx⟩ := onto (i,p)
    obtain ⟨v,S,T,_,hd,eq,goal⟩ := hits x E he
    rw [hx] at goal
    obtain ⟨r,hr,hrp⟩ := goal
    refine ⟨r,hd.mono_left hr,hrp.1,?_⟩
    intro j hj
    have hg' : Ag g v T := fun k hk => congrArg Prod.fst (eq hk)
    exact ((hg'.left (side h i)) _ (hr ⟨j,hj,rfl⟩).1).trans (hrp.2 j hj)
  exact ⟨g,by simpa [side] using all false,by simpa [side] using all true⟩

theorem factorization (X : Type u) [Infinite X] :
    ∃ t : MulAut (FreeGroup X), (∀ w, Abelianization.of (t w) = Abelianization.of w) ∧
      ∀ g : MulAut (FreeGroup X), (∀ w, Abelianization.of (g w) = Abelianization.of w) →
        ∃ p q : Equiv.Perm X,
          g = (freeGroupCongr p * t * (freeGroupCongr p)⁻¹) *
            (freeGroupCongr q * t * (freeGroupCongr q)⁻¹)⁻¹ := by
  obtain ⟨t,ht,_⟩ := simultaneous (1 : Aut X) ia_one
  refine ⟨t,ht.1,?_⟩
  intro g hg
  obtain ⟨b,hb,hgb⟩ := simultaneous g hg
  obtain ⟨p,hp⟩ := matching t _ ht hgb
  obtain ⟨q,hq⟩ := matching t _ ht hb
  refine ⟨p,q,?_⟩
  change g = (ren p * t * (ren p)⁻¹) * (ren q * t * (ren q)⁻¹)⁻¹
  rw [← hp, ← hq, mul_inv_cancel_right]

theorem kourovka_16_91 (X : Type u) [Infinite X] :
    ∃ t : MulAut (FreeGroup X), (∀ w, Abelianization.of (t w) = Abelianization.of w) ∧
      (Subgroup.normalClosure ({t} : Set (MulAut (FreeGroup X))) : Set (MulAut (FreeGroup X))) =
        {g | ∀ w, Abelianization.of (g w) = Abelianization.of w} := by
  obtain ⟨t,ht,fac⟩ := factorization X
  let N : Subgroup (Aut X) := {
    carrier := {a | IA a}
    one_mem' := ia_one
    mul_mem' := fun ha hb => IA.mul ha hb
    inv_mem' := fun ha => IA.inv ha }
  have : N.Normal := ⟨fun _ h b => IA.conj h b⟩
  refine ⟨t,ht,Set.Subset.antisymm ?_ ?_⟩
  · exact Subgroup.normalClosure_le_normal (N := N) (Set.singleton_subset_iff.mpr ht)
  · intro g hg
    obtain ⟨p,q,h⟩ := fac g hg
    have conj (u : Aut X) : u * t * u⁻¹ ∈ Subgroup.normalClosure ({t} : Set (Aut X)) :=
      (inferInstance : (Subgroup.normalClosure ({t} : Set (Aut X))).Normal).conj_mem t
        (Subgroup.subset_normalClosure (Set.mem_singleton t)) u
    rw [h]
    exact Subgroup.mul_mem _ (conj _) (Subgroup.inv_mem _ (conj _))
end IAG
