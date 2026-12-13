import K1829.ProjectBase

set_option autoImplicit false

namespace K1829.Projection
open SemidirectProduct
variable {F : GClass} {V L P : Type} [Group V] [Group L] [Group P]
variable {φ : P →* MulAut V} (f : L →* V ⋊[φ] P)

def rho : L →* P := SemidirectProduct.rightHom.comp f

theorem rho_surjective (hf : Function.Surjective f) : Function.Surjective (rho f) :=
  SemidirectProduct.rightHom_surjective.comp hf

def graphHom : L →* V ⋊[φ.comp (rho f)] L where
  toFun x := ⟨(f x).left,x⟩
  map_one' := SemidirectProduct.ext (by change (f 1).left = 1; rw [map_one]; rfl) rfl
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    change (f (x*y)).left = (f x).left * φ (f x).right (f y).left
    rw [map_mul]
    rfl

theorem graphHom_injective : Function.Injective (graphHom f) :=
  fun _ _ he => congrArg SemidirectProduct.right he

private theorem reorder (hc : ∀ v w : V, Commute v w) (a b c d : V) :
    a * b * (c * d)⁻¹ = a * c⁻¹ * (b * d⁻¹) := by
  rw [mul_inv_rev, mul_assoc, ← mul_assoc b, (hc (b * d⁻¹) c⁻¹).eq, mul_assoc]

/-- Subtract the cocycle supplied by f. Its graph is the inverse image of the complement. -/
def subtractGraph (hc : ∀ v w : V, Commute v w) :
    V ⋊[φ.comp (rho f)] L →* V ⋊[φ] P where
  toFun z := ⟨z.left * (f z.right).left⁻¹, (f z.right).right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change 1 * (f 1).left⁻¹ = 1
      rw [map_one, one_left, inv_one, one_mul]
    · change (f 1).right = 1
      rw [map_one]
      rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change x.left * φ (f x.right).right y.left * (f (x.right * y.right)).left⁻¹ =
        x.left * (f x.right).left⁻¹ *
          φ (f x.right).right (y.left * (f y.right).left⁻¹)
      rw [map_mul f, mul_left, map_mul, map_inv]
      exact reorder hc _ _ _ _
    · change (f (x.right*y.right)).right = (f x.right).right * (f y.right).right
      rw [map_mul]
      rfl

theorem subtract_surjective (hc : ∀ v w : V, Commute v w) (hf : Function.Surjective f) :
    Function.Surjective (subtractGraph f hc) := by
  rintro ⟨v,p⟩
  obtain ⟨l,hl⟩ := hf ⟨1,p⟩
  refine ⟨⟨v,l⟩, ?_⟩
  change (⟨v * (f l).left⁻¹, (f l).right⟩ : V ⋊[φ] P) = _
  rw [hl]
  exact SemidirectProduct.ext (by change v * 1⁻¹ = v; simp) rfl

theorem inr_mem_iff (x : V ⋊[φ] P) :
    x ∈ (inr : P →* V ⋊[φ] P).range ↔ x.left = 1 := by
  constructor
  · rintro ⟨y,rfl⟩
    rfl
  · intro hx
    exact ⟨x.right, SemidirectProduct.ext hx.symm rfl⟩

theorem subtract_comap (hc : ∀ v w : V, Commute v w) :
    (inr : P →* V ⋊[φ] P).range.comap (subtractGraph f hc) = (graphHom f).range := by
  ext x
  rw [Subgroup.mem_comap, inr_mem_iff]
  change (x.left * (f x.right).left⁻¹ = 1) ↔ _
  rw [mul_inv_eq_one]
  constructor
  · intro hx
    exact ⟨x.right, SemidirectProduct.ext hx.symm rfl⟩
  · rintro ⟨y,rfl⟩
    rfl

theorem push_comap (ρ : L →* P) (φ : P →* MulAut V) :
    (inr : P →* V ⋊[φ] P).range.comap (push φ ρ) =
      (inr : L →* V ⋊[φ.comp ρ] L).range := by
  ext x
  rw [Subgroup.mem_comap, inr_mem_iff, inr_mem_iff]
  rfl

theorem covers_graph (hf : Function.Surjective f) :
    Covers (graphHom f).range (inr : L →* V ⋊[φ.comp (rho f)] L).range := by
  rintro ⟨v,l⟩
  obtain ⟨x,hx⟩ := hf ⟨v,1⟩
  refine ⟨graphHom f x, ⟨x,rfl⟩, inr (x⁻¹*l), ⟨_,rfl⟩, ?_⟩
  apply SemidirectProduct.ext
  · change (f x).left * φ (f x).right 1 = v
    rw [hx, map_one, mul_one]
  · exact mul_inv_cancel_left x l

theorem graph_step (r : Rules F) [Finite V]
    (hc : ∀ v w : V, Commute v w) (hpc : ∀ u v : P, Commute u v)
    (hf : Function.Surjective f) (hL : F L) [Finite P]
    (hA : Abnormal ((graphHom f).range))
    (hB : Abnormal (inr : L →* V ⋊[φ.comp (rho f)] L).range) :
    F (V ⋊[φ] P) := by
  let : Finite L := r.finite hL
  let : Finite (V ⋊[φ.comp (rho f)] L) := finiteSD _
  apply cancel r φ (rho f) (rho_surjective f hf) hpc hL
  exact r.abnormal _ _
    (solvableSD _ (Group.isSolvable_of_comm fun v w => (hc v w).eq) (r.solv hL))
    hA hB (viaRange r _ (graphHom_injective f) hL)
    (viaRange r _ inr_injective hL) (covers_graph f hf)

end K1829.Projection
