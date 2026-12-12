import Kourovka1751.Boolean
import Kourovka1751.Chain

/-!
Assemble the countable and uncountable cases by induction on cardinals.
The assembly parameters are internal. The public theorem in Theorem.lean
discharges all of them. This avoids recursive elaboration on subgroup types.
-/

set_option autoImplicit false
open Filter Topology Set Cardinal
noncomputable section
namespace K1751
universe u

variable {k : ℕ}

def Heredity (k : ℕ) : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    Bound G k → ∀ H : Subgroup G, Bound H k

def BaseStep (k : ℕ) : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    ℵ₀ < #G → (∀ J : Subgroup G, Bound J k) →
    (∀ J : Subgroup G, #J < #G → Goal J) →
    ∃ B : Subgroup G, (B : Set G).Countable ∧ LocalBase B

def IndexStep (k : ℕ) : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {B : Subgroup G}, ℵ₀ < #G → Bound G k → (B : Set G).Countable → LocalBase B →
    ∃ K : Subgroup G, K.FiniteIndex ∧ ∃ D : Subgroup K,
      (D : Set K).Countable ∧ LocalBase D ∧ Moves D

def PrefixStep (k : ℕ) : Prop :=
  ∀ {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LinearOrder I] [OrderBot I] [WellFoundedLT I] {B : Subgroup G} (R : Ranks G I B),
    (B : Set G).Countable → Bound G k → Growth R ∧ Covered (univ : Set G)

def CodeStep (k : ℕ) : Prop :=
  ∀ {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LinearOrder I] [OrderBot I] [WellFoundedLT I] {B : Subgroup G} (R : Ranks G I B),
    (B : Set G).Countable → Moves B → Growth R → Covered (univ : Set G) →
    Bound G k → AllSq G

private theorem countableCase {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (code : CodeStep.{u} k)
    (hb : Bound G k) (hc : #G ≤ ℵ₀) : AllSq G := by
  have : Countable G := mk_le_aleph0_iff.mp hc
  let R : Ranks G (ULift.{u} ℕ) ⊤ :=
    ⟨fun _ => ⊥, by simp, by simp, by simp, fun _ => .of_forall fun _ _ => Subgroup.mem_top _⟩
  refine code R (Set.countable_univ.mono (Set.subset_univ _)) ?_ ?_ ?_ hb
  · intro t
    exact .of_forall fun v =>
      ⟨t⁻¹ * (v⁻¹ * (t * v)),Subgroup.mem_top _,by simp⟩
  · exact ⟨fun _ => 0,fun _ _ => .of_forall fun v hv => False.elim (hv (Subgroup.mem_top _))⟩
  · obtain ⟨e,he⟩ := Set.countable_univ.exists_eq_range (Set.univ_nonempty (α := G))
    refine ⟨fun n => {e n},?_,?_⟩
    · intro n
      refine ⟨fun _ => Set.univ,fun x _ => ⟨isOpen_univ,mem_univ _⟩,?_⟩
      intro z
      exact ⟨univ,univ_mem,fun _ hx _ hy _ _ => (mem_singleton_iff.mp hx).trans
        (mem_singleton_iff.mp hy).symm⟩
    · intro x hx
      obtain ⟨n,hn⟩ := show x ∈ range e by rw [← he]; exact hx
      exact ⟨n,mem_singleton_iff.mpr hn.symm⟩

theorem assemble (her : Heredity.{u} k) (base : BaseStep.{u} k)
    (idx : IndexStep.{u} k) (pref : PrefixStep.{u} k) (code : CodeStep.{u} k)
    (κ : Cardinal.{u}) :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
      #G = κ → Bound G k → Goal G := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro G _ _ _ _ he hb
    have sub := her hb
    apply sq_goal sub
    by_cases hu : ℵ₀ < #G
    · have sm : ∀ H : Subgroup G, #H < #G → Goal H := by
        intro H hH
        exact ih (#H) (hH.trans_eq he) H rfl (sub H)
      obtain ⟨B,hc,hl⟩ := base hu sub sm
      obtain ⟨K,hfi,D,hD,loc,hm⟩ := idx hu hb hc hl
      apply allSq_of_finiteIndex K
      apply sq_goal (her (sub K))
      by_cases hK : ℵ₀ < #K
      · obtain ⟨I, il, ib, iw, ⟨R⟩⟩ := rank_model hK hD loc
        obtain ⟨hg, hv⟩ := pref R hD (sub K)
        exact code R hD hm hg hv (sub K)
      · exact countableCase code (sub K) (le_of_not_gt hK)
    · exact countableCase code hb (le_of_not_gt hu)

end K1751
