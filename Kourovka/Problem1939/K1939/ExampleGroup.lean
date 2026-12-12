import K1939.ExampleAction
import K1939.Factors

/-! Projections onto the two good factors, and the Frattini inclusion. -/
set_option autoImplicit false
open scoped commutatorElement
open Subgroup SemidirectProduct
namespace K1939.Example

abbrev X := E ⋊[act] B
abbrev G₁ := V ⋊[actV] D
abbrev G₂ := T ⋊[actT] C

theorem finite_X : Finite X := Finite.of_equiv (E × B) equivProd.symm

theorem card_X : Nat.card X = 50000 := by
  let e : E ≃ U × k × U := ⟨fun x => (x.u,x.t,x.w), fun x => ⟨x.1,x.2.1,x.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  let b : B ≃ I × I := ⟨fun x => (x.i,x.j), fun x => ⟨x.1,x.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [SemidirectProduct.card, Nat.card_congr e, Nat.card_congr b]
  simp [U, k, I, Nat.card_eq_fintype_card, ZMod.card]

theorem good_first : F G₁ := by
  apply F_semidirect actV _ (IsPGroup.of_card card_D) D_pairs
  apply IsPGroup.of_card (n := 2)
  simp [V,U,k,Nat.card_eq_fintype_card,ZMod.card]

theorem good_second : F G₂ := by
  apply F_semidirect actT _ _ (fun a b => Or.inl (mul_comm a b))
  · apply IsPGroup.of_card (n := 1)
    simp [T,k,Nat.card_eq_fintype_card,ZMod.card]
  · apply IsPGroup.of_card (n := 2)
    simp [C,I,Nat.card_eq_fintype_card,ZMod.card]

def f : X →* G₁ where
  toFun x := ⟨Multiplicative.ofAdd x.left.u, toD x.right⟩
  map_one' := rfl
  map_mul' x y := SemidirectProduct.ext rfl (map_mul toD x.right y.right)

def g : X →* G₂ where
  toFun x := ⟨Multiplicative.ofAdd x.left.t, toC x.right⟩
  map_one' := rfl
  map_mul' x y := SemidirectProduct.ext rfl (map_mul toC x.right y.right)

abbrev Z : Subgroup X := f.ker ⊓ g.ker

theorem in_Z (w : U) : (inl (z w) : X) ∈ Z := ⟨rfl,rfl⟩

theorem of_Z {x : X} (h : x ∈ Z) : ∃ w : U, x = inl (z w) := by
  have hf : f x = 1 := h.1
  have hg : g x = 1 := h.2
  refine ⟨x.left.w, SemidirectProduct.ext ?_ ?_⟩
  · exact E.ext (congrArg (fun a : G₁ => a.left.toAdd) hf)
      (congrArg (fun a : G₂ => a.left.toAdd) hg) rfl
  · exact joint_inj x.right (congrArg (fun a : G₁ => a.right) hf)
      (congrArg (fun a : G₂ => a.right) hg)

/-- A supplement to Z has elements above every pair (u,t) of first coordinates. -/
theorem lift_pair (H : Subgroup X) (hs : H ⊔ Z = ⊤) (u : U) (t : k) :
    ∃ w : U, (inl (⟨u,t,w⟩ : E) : X) ∈ H := by
  have hm : (inl (⟨u,t,0⟩ : E) : X) ∈ H ⊔ Z := by rw [hs]; exact mem_top _
  obtain ⟨y,hy,a,ha,e⟩ := mem_sup_of_normal_right.mp hm
  obtain ⟨w,rfl⟩ := of_Z ha
  have he : y = (inl ((⟨u,t,0⟩ : E) * (z w)⁻¹) : X) := by
    rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq]
    exact e
  rw [he] at hy
  refine ⟨((⟨u,t,0⟩ : E) * (z w)⁻¹).w, ?_⟩
  have hw : (⟨u,t,0⟩ : E) * (z w)⁻¹ =
      ⟨u,t,((⟨u,t,0⟩ : E) * (z w)⁻¹).w⟩ := by
    apply E.ext
    · change u + -(0 : U) = u
      simp
    · change t + -(0 : k) = t
      simp
    · rfl
  exact (congrArg (fun e : E => (inl e : X) ∈ H) hw).mp hy

theorem frattini_bound : Z ≤ frattini X := by
  unfold frattini Order.radical
  refine le_iInf fun H => le_iInf fun hm => ?_
  change IsCoatom H at hm
  by_contra hn
  have hs : H ⊔ Z = ⊤ := hm.2 _ (lt_of_le_of_ne le_sup_left
    (fun h => hn (le_trans le_sup_right h.ge)))
  apply hn
  intro x hx
  obtain ⟨u,rfl⟩ := of_Z hx
  obtain ⟨w,hw⟩ := lift_pair H hs u 0
  obtain ⟨v,hv⟩ := lift_pair H hs 0 1
  rw [← z_comm u w v, map_commutatorElement, commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem hw hv) (H.inv_mem hw)) (H.inv_mem hv)

end K1939.Example
