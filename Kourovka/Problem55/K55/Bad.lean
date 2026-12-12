import K55.InitialArray
import K55.TowerStable
import K55.ResidueTwists
import K55.LinearObstruction

/-! The open conditions used at each stage of the Laurent descent. -/
noncomputable section
set_option autoImplicit false
namespace K55

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

structure Bad (R : Subring K) (α β : RingAut K) : Prop where
  comm : ∀ a, β (α a) = α (β a)
  arrays : ∃ m : ℕ, 0 < m ∧ ∃ A : Set ℕ, A.Infinite ∧
    ∃ c e : ℕ → K, Twists R α β c e A ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V),
      Nonempty (ArrayData R α β m ((2 : K)^(m*m)) c e A V)

theorem bad_linear [CharZero K] {R : Subring K} {α β : RingAut K}
    (h : Bad R α β) (ha : ∀ a, α a = a) (hb : ∀ a, β a = a) : False := by
  obtain ⟨m,hm,A,hA,c,e,_,V,_,_,_,⟨D⟩⟩ := h.arrays
  obtain ⟨n,hn⟩ := hA.nonempty
  obtain ⟨x,hx⟩ := D.survives n hn
  have : Nontrivial V := ⟨_,_,hx⟩
  let P : V ≃ₗ[K] V := { D.P with
    map_smul' := fun a x => by
      change D.P (a • x) = a • D.P x
      rw [D.semiP,ha] }
  let Q : V ≃ₗ[K] V := { D.Q with
    map_smul' := fun a x => by
      change D.Q (a • x) = a • D.Q x
      rw [D.semiQ,hb] }
  exact linear_obstruction P Q (mul_pos hm hm) D.comm

def restrictAut (F : Subfield K) (σ : RingAut K) (h : ∀ x, σ x ∈ F ↔ x ∈ F) :
    RingAut F where
  toFun x := ⟨_, (h _).mpr x.property⟩
  invFun x := ⟨σ.symm x, (h _).mp (by rw [σ.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply _)
  right_inv x := Subtype.ext (σ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)

theorem opW (F : Subfield K) (f : A →+ V) (σ : RingAut K) (τ : RingAut F)
    (hσ : ∀ x : F, (τ x).val = σ x) (g : Γ)
    (P : V ≃+ V) (hs : ∀ a x, P (a • x) = σ a • P x)
    (he : ∀ a, P (f a) = f (act g a)) :
    ∃ Q : W F f ≃+ W F f, (∀ a x, Q (a • x) = τ a • Q x) ∧
      ∀ a, Q (projectW F f a) = projectW F f (act g a) := by
  have st : ∀ x, σ x ∈ F.toSubring ↔ x ∈ F.toSubring := by
    intro x
    constructor
    · intro hx
      let y : F := ⟨_,hx⟩
      have eq : ((τ.symm y).val : K) = x := σ.injective
        ((hσ _).symm.trans (congrArg Subtype.val (τ.apply_symm_apply y)))
      exact eq ▸ (τ.symm y).property
    · intro hx
      rw [show σ x = _ from (hσ ⟨x,hx⟩).symm]
      exact (τ ⟨x,hx⟩).property
  have h (x : V) : P x ∈ W F f ↔ x ∈ W F f := stable_span f F.toSubring g P σ hs st he x
  let Q : W F f ≃+ W F f := {
    toFun x := ⟨_,(h _).mpr x.property⟩
    invFun x := ⟨P.symm x, (h _).mp (by rw [P.apply_symm_apply]; exact x.property)⟩
    left_inv x := Subtype.ext (P.symm_apply_apply _)
    right_inv x := Subtype.ext (P.apply_symm_apply _)
    map_add' x y := Subtype.ext (map_add P x.val y.val) }
  refine ⟨Q, ?_,fun a => Subtype.ext (he a)⟩
  intro a x
  apply Subtype.ext
  change P (a.val • x.val) = (τ a).val • P x.val
  rw [hs,hσ]

end K55

