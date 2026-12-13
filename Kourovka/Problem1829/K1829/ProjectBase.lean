import K1829.Defs

set_option autoImplicit false

namespace K1829.Projection
open SemidirectProduct
variable {F : GClass} {Q L U : Type} [Group Q] [Group L] [Group U]

theorem finiteSD [Finite Q] [Finite U] (φ : U →* MulAut Q) : Finite (Q ⋊[φ] U) :=
  Finite.of_equiv (Q × U) SemidirectProduct.equivProd.symm

theorem solvableSD (φ : U →* MulAut Q) (hq : Group.IsSolvable Q)
    (hu : Group.IsSolvable U) : Group.IsSolvable (Q ⋊[φ] U) :=
  Group.isSolvable_of_ker_le_range (inl : Q →* Q ⋊[φ] U) rightHom
    (SemidirectProduct.range_inl_eq_ker_rightHom.symm.le)

theorem viaRange {D H : Type} [Group D] [Group H] (r : Rules F)
    (f : D →* H) (hi : Function.Injective f) (hd : F D) : F f.range :=
  r.iso (MonoidHom.ofInjective hi) hd

theorem viaSubgroup {D H : Type} [Group D] [Group H] (r : Rules F)
    (f : D →* H) (hi : Function.Injective f) (hd : F D) (S : Subgroup H)
    (hs : ∀ x, x ∈ S ↔ ∃ y, f y = x) : F S := by
  have hh : S = f.range := Subgroup.ext hs
  rw [hh]
  exact viaRange r f hi hd

/-- The semidirect product with the action pulled back along ρ maps to the original one. -/
def push (φ : U →* MulAut Q) (ρ : L →* U) : Q ⋊[φ.comp ρ] L →* Q ⋊[φ] U where
  toFun z := ⟨z.left, ρ z.right⟩
  map_one' := SemidirectProduct.ext rfl (map_one ρ)
  map_mul' a b := SemidirectProduct.ext rfl (map_mul ρ a.right b.right)

theorem push_surjective (φ : U →* MulAut Q) (ρ : L →* U) (hρ : Function.Surjective ρ) :
    Function.Surjective (push φ ρ) := by
  rintro ⟨v,u⟩
  obtain ⟨l,rfl⟩ := hρ u
  exact ⟨⟨v,l⟩, rfl⟩

def fiber (φ : U →* MulAut Q) (ρ : L →* U) :
    Q ⋊[φ.comp ρ] L →* L × (Q ⋊[φ] U) :=
  SemidirectProduct.rightHom.prod (push φ ρ)

theorem fiber_injective (φ : U →* MulAut Q) (ρ : L →* U) :
    Function.Injective (fiber φ ρ) := by
  intro a b h
  exact SemidirectProduct.ext
    (congrArg (fun z : L × (Q ⋊[φ] U) => z.2.left) h)
    (congrArg Prod.fst h)

theorem mem_fiber (φ : U →* MulAut Q) (ρ : L →* U) (z : L × (Q ⋊[φ] U)) :
    z ∈ (fiber φ ρ).range ↔ ρ z.1 = z.2.right := by
  constructor
  · rintro ⟨a,rfl⟩
    rfl
  · intro hz
    exact ⟨⟨z.2.left,z.1⟩, Prod.ext rfl (SemidirectProduct.ext rfl hz)⟩

theorem normal_fiber (φ : U →* MulAut Q) (ρ : L →* U) (hc : ∀ u v : U, Commute u v) :
    (fiber φ ρ).range.Normal := by
  constructor
  intro z hz g
  rw [mem_fiber] at hz ⊢
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
    map_mul, map_inv, mul_right, inv_right, hz]
  rw [(hc (ρ g.1) z.2.right).eq, (hc g.2.right z.2.right).eq]
  simp [mul_assoc]

theorem cancel [Finite Q] [Finite U] (r : Rules F)
    (φ : U →* MulAut Q) (ρ : L →* U) (hρ : Function.Surjective ρ)
    (hc : ∀ u v : U, Commute u v) (hL : F L) (hD : F (Q ⋊[φ.comp ρ] L)) :
    F (Q ⋊[φ] U) := by
  let : Finite L := r.finite hL
  let : Finite (Q ⋊[φ] U) := finiteSD φ
  let i := MonoidHom.inl L (Q ⋊[φ] U)
  let j := MonoidHom.inr L (Q ⋊[φ] U)
  have ii : Function.Injective i := fun _ _ he => congrArg Prod.fst he
  have ji : Function.Injective j := fun _ _ he => congrArg Prod.snd he
  have ni : i.range.Normal := by
    constructor
    rintro _ ⟨l,rfl⟩ g
    exact ⟨g.1 * l * g.1⁻¹, Prod.ext rfl (by change 1 = g.2 * 1 * g.2⁻¹; simp)⟩
  have nj : j.range.Normal := by
    constructor
    rintro _ ⟨y,rfl⟩ g
    exact ⟨g.2 * y * g.2⁻¹, Prod.ext (by change 1 = g.1 * 1 * g.1⁻¹; simp) rfl⟩
  have hf : F (fiber φ ρ).range := viaRange r _ (fiber_injective φ ρ) hD
  have htop : (fiber φ ρ).range ⊔ i.range = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    rintro ⟨l,y⟩
    obtain ⟨x,hx⟩ := hρ y.right
    have hm : (x,y) ∈ (fiber φ ρ).range := (mem_fiber φ ρ _).mpr hx
    have hi : (x⁻¹*l, (1 : Q ⋊[φ] U)) ∈ i.range := ⟨_,rfl⟩
    have ht : (x,y) * (x⁻¹*l,1) ∈ (fiber φ ρ).range ⊔ i.range :=
      Subgroup.mul_mem _ (Subgroup.mem_sup_left hm) (Subgroup.mem_sup_right hi)
    simpa only [Prod.mk_mul_mk, mul_inv_cancel_left, mul_one] using ht
  have he := r.join _ _ (normal_fiber φ ρ hc) ni hf (viaRange r i ii hL) htop
  exact r.iso (MonoidHom.ofInjective ji).symm (r.normal he _ nj)

def complementNorm (φ : U →* MulAut Q) : Subgroup (Q ⋊[φ] U) :=
  Subgroup.normalizer ((inr : U →* Q ⋊[φ] U).range : Set (Q ⋊[φ] U))

theorem index_inr [Finite Q] [Finite U] (φ : U →* MulAut Q) :
    (inr : U →* Q ⋊[φ] U).range.index = Nat.card Q := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := U))
  have hin : Nat.card U = Nat.card (inr : U →* Q ⋊[φ] U).range :=
    Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).toEquiv
  conv_lhs => lhs; rw [hin]
  rw [Subgroup.card_mul_index, SemidirectProduct.card, Nat.mul_comm]

theorem prime_not_index [Finite Q] [Finite U] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (φ : U →* MulAut Q) (hQ : IsPGroup q Q) :
    ¬p ∣ (inr : U →* Q ⋊[φ] U).range.index := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp hQ
  rw [index_inr, hm]
  exact hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hne).pow_right m)

end K1829.Projection
