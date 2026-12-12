import Kourovka1489.PairChoice
import Kourovka1489.GradedKernels

/-! Avoiding subspaces using the degree-one images of group elements. -/
namespace Kourovka1489.Pair
open Kourovka1489.Graded
universe u
variable {G : Type u} [Group G] {p i j B : ℕ} [Fact p.Prime]

theorem first_mul (p : ℕ) (x y : G) : first p (x*y) = first p x + first p y := by
  apply Subtype.ext
  have hx : x ∈ gamma G 0 := Subgroup.mem_top _
  have hy : y ∈ gamma G 0 := Subgroup.mem_top _
  change reduce G p (symb ((gamma G 0).mul_mem hx hy)) = reduce G p (symb hx)+reduce G p (symb hy)
  rw [symb_mul, map_add]

theorem first_surj (p : ℕ) : Function.Surjective (first (G:=G) p) := by
  intro e
  obtain ⟨x,hx,he⟩ := (mem_W_iff (i:=0) e.val).mp e.property
  exact ⟨x,Subtype.ext he⟩

def bracketSubgroup (v : ModLie G p) (V : Submodule (ZMod p) (ModLie G p)) : Subgroup G where
  carrier := {x | ⁅v, gen G p (first p x)⁆ ∈ V}
  one_mem' := by
    have h : first p (1:G) = 0 := by
      have hh := first_mul p (1:G) 1
      rw [one_mul] at hh
      exact (add_left_cancel (show first p (1:G)+0 = first p 1 + first p 1 by simpa using hh)).symm
    simp only [Set.mem_ofPred_eq,h,map_zero]
    apply (congrArg (fun t : ModLie G p => t ∈ V) (lie_zero v (M := ModLie G p))).mpr
    exact V.zero_mem
  mul_mem' := by
    intro x y hx hy
    change ⁅v,gen G p (first p (x*y))⁆ ∈ V
    rw [first_mul,map_add]
    apply (congrArg (fun t : ModLie G p => t ∈ V) (LieRing.lie_add v (gen G p (first p x)) (gen G p (first p y)))).mpr
    exact V.add_mem hx hy
  inv_mem' := by
    intro x hx
    have h : first p x⁻¹ = -first p x := by
      apply Subtype.ext
      have ht : x ∈ gamma G 0 := Subgroup.mem_top _
      change reduce G p (symb ((gamma G 0).inv_mem ht)) = -reduce G p (symb ht)
      rw [symb_inv, map_neg]
    change ⁅v,gen G p (first p x⁻¹)⁆ ∈ V
    rw [h,map_neg]
    apply (congrArg (fun t : ModLie G p => t ∈ V) (lie_neg v (gen G p (first p x)))).mpr
    exact V.neg_mem hx

variable [Finite G]

theorem bracket_small (hG : IsPGroup p G) (v : ModLie G p)
    (V : Submodule (ZMod p) (ModLie G p)) (h : ∃ e, ⁅v, gen G p e⁆ ∉ V) :
    Small p 1 {x : G | ⁅v,gen G p (first p x)⁆ ∈ V} := by
  apply subgroup Fact.out hG (bracketSubgroup v V)
  intro he
  obtain ⟨e,he'⟩ := h
  obtain ⟨x,rfl⟩ := first_surj p e
  exact he' (show x ∈ bracketSubgroup v V by rw [he]; trivial)

theorem choose_ker (hG : IsPGroup p G)
    (hd : Module.finrank (ZMod p) (W G p (i+1)) = 2) (hw : width G p (i+1) = 1)
    (X : W G p 1) :
    ∃ v ∈ W G p (i+1), v ≠ 0 ∧ ⁅v,gen G p X⁆ = 0 := by
  let : Group.IsNilpotent G := hG.isNilpotent
  let T : W G p (i+1) →ₗ[ZMod p] W G p (i+2) :=
    { toFun := fun v => ⟨⁅v.val,gen G p X⁆,lie_W (j:=0) v.property X.property⟩
      map_add' := fun v w => Subtype.ext (add_lie v.val w.val _)
      map_smul' := fun c v => Subtype.ext (smul_lie c v.val _) }
  have hle : Module.finrank (ZMod p) (W G p (i+2)) ≤ width G p (i+1) := finrank_le_width hG (i+1)
  have hn : LinearMap.ker T ≠ ⊥ := by
    intro he
    have hh := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    omega
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨v.val,v.property,by simpa using hne,congrArg Subtype.val (LinearMap.mem_ker.mp hv)⟩

theorem choose_outside (hG : IsPGroup p G) (U : Set G) (hU : Small p B U)
    (hlarge : 2*B+2 < p)
    (hi : Module.finrank (ZMod p) (W G p (i+1)) = 2) (hw : width G p (i+1) = 1)
    (hj : Module.finrank (ZMod p) (W G p (j+1)) = 2)
    (hdet : ∀ v ∈ W G p (i+1), v ≠ 0 → ∃ e, ⁅v, gen G p e⁆ ≠ 0)
    (hcov : ∀ v ∈ W G p j, v ≠ 0 → ∀ w ∈ W G p (j+1), ∃ e, ⁅v, gen G p e⁆ = w)
    (x : G) {b : ModLie G p} (hb : b ∈ W G p j) (hb₀ : ⁅b,gen G p (first p x)⁆ ≠ 0) :
    ∃ y : G, y ∉ U ∧ x*y ∉ U ∧
      (∃ u ∈ W G p (i+1), ⁅u,gen G p (first p x)⁆ = 0 ∧ ⁅u,gen G p (first p y)⁆ ≠ 0) ∧
      ⁅b,gen G p (first p y)⁆ ∉ Submodule.span (ZMod p) {⁅b,gen G p (first p x)⁆} := by
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨u,hu,hne,hx⟩ := choose_ker hG hi hw (first p x)
  have hA := bracket_small hG u ⊥ (by simpa using hdet u hu hne)
  let V := Submodule.span (ZMod p) {⁅b,gen G p (first p x)⁆}
  have hB : ∃ e, ⁅b,gen G p e⁆ ∉ V := by
    by_contra! hall
    have hs : W G p (j+1) ≤ V := by
      intro w hw'
      obtain ⟨e,rfl⟩ := hcov b hb (by intro he; simp [he] at hb₀) w hw'
      exact hall e
    have hle := Submodule.finrank_mono hs
    have hr : Module.finrank (ZMod p) V = 1 := finrank_span_singleton hb₀
    omega
  have he := bracket_small hG b V hB
  obtain ⟨y,hy⟩ := (((hU.union (hU.shift x)).union hA).union he).avoid (by omega)
  simp only [Set.mem_union,Set.mem_preimage,Set.mem_ofPred_eq,Submodule.mem_bot,not_or] at hy
  exact ⟨y,hy.1.1.1,hy.1.1.2,⟨u,hu,hx,hy.1.2⟩,hy.2⟩

end Kourovka1489.Pair
