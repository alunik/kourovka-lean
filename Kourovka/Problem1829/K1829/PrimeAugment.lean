import K1829.Defs

set_option autoImplicit false
namespace K1829
namespace PrimeAux

variable (U R : Type) [CommGroup U] [Group R] [Fintype R]

/-- The multiplicative version of the sum-zero subgroup. -/
def aug : Subgroup (R → U) where
  carrier := {f | ∏ i : R, f i = 1}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg
    change ∏ i, f i = 1 at hf
    change ∏ i, g i = 1 at hg
    change ∏ i, f i * g i = 1
    rw [Finset.prod_mul_distrib, hf, hg, one_mul]
  inv_mem' := by
    intro f hf
    change ∏ i, f i = 1 at hf
    change ∏ i, (f i)⁻¹ = 1
    rw [Finset.prod_inv_distrib, hf, inv_one]

def shift (r : R) (f : aug U R) : aug U R :=
  ⟨fun i => f.1 (r⁻¹ * i), (Fintype.prod_equiv (Equiv.mulLeft r⁻¹)
      (fun i => f.1 (r⁻¹ * i)) f.1 (fun _ => rfl)).trans f.property⟩

def shiftAction : R →* MulAut (aug U R) where
  toFun r :=
    { toFun := shift U R r
      invFun := shift U R r⁻¹
      left_inv := by
        intro f
        apply Subtype.ext
        funext i
        change f.1 (r⁻¹ * ((r⁻¹)⁻¹ * i)) = f.1 i
        simp
      right_inv := by
        intro f
        apply Subtype.ext
        funext i
        change f.1 ((r⁻¹)⁻¹ * (r⁻¹ * i)) = f.1 i
        simp
      map_mul' := by intros; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext i
    change f.1 ((1 : R)⁻¹ * i) = f.1 i
    simp
  map_mul' := by
    intro r s
    apply MulEquiv.ext
    intro f
    apply Subtype.ext
    funext i
    change f.1 ((r * s)⁻¹ * i) = f.1 (s⁻¹ * (r⁻¹ * i))
    simp [mul_assoc]

theorem shiftFree {p : ℕ} (hu : IsPGroup p U) (hco : p.Coprime (Nat.card R)) :
    FixedFree (shiftAction U R) := by
  intro f hf
  have hc (i : R) : f.1 i = f.1 1 := by
    have hi := congrArg (fun z : aug U R => z.1 i) (hf i)
    change f.1 (i⁻¹ * i) = f.1 i at hi
    simpa using hi.symm
  have hpow : f.1 1 ^ Nat.card R = 1 := by
    have he : ∏ i, f.1 i = 1 := f.property
    rw [Finset.prod_congr rfl (fun i _ => hc i)] at he
    simpa [Nat.card_eq_fintype_card] using he
  have he : f.1 1 = 1 := (hu.powEquiv hco).injective (by
    simp only [IsPGroup.powEquiv_apply, hpow, one_pow])
  exact Subtype.ext (funext fun i => (hc i).trans he)

theorem embed (a : R) (ha : a ≠ 1) : ∃ i : U →* aug U R, Function.Injective i := by
  classical
  let f (u : U) (i : R) := (if i = 1 then u else 1) * (if i = a then u⁻¹ else 1)
  have hf (u : U) : f u ∈ aug U R := by
    change ∏ i, f u i = 1
    unfold f
    rw [Finset.prod_mul_distrib]
    simp
  let i : U →* aug U R :=
    { toFun := fun u => ⟨f u, hf u⟩
      map_one' := by
        apply Subtype.ext
        funext t
        change f 1 t = 1
        simp [f]
      map_mul' := by
        intro u v
        apply Subtype.ext
        funext t
        change f (u * v) t = f u t * f v t
        by_cases h : t = 1
        · simp [f, h, ha.symm]
        · by_cases h' : t = a
          · simp [f, h', ha, mul_comm]
          · simp [f, h, h'] }
  refine ⟨i, ?_⟩
  intro u v e
  have he := congrArg (fun z : aug U R => z.1 1) e
  change f u 1 = f v 1 at he
  simpa [f, ha.symm] using he

end PrimeAux

theorem augmentation {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (U R : Type) [Group U] [Group R] [Finite U] [Finite R]
    (hu : IsPGroup p U) (hcy : IsCyclic U) (hR : Nat.card R = r) :
    ∃ (V : Type) (_ : Group V) (_ : Finite V), IsPGroup p V ∧ (∀ v w : V, Commute v w) ∧
      ∃ (φ : R →* MulAut V), FixedFree φ ∧ ∃ i : U →* V, Function.Injective i := by
  let : Fact p.Prime := ⟨hp⟩
  let : CommGroup U := IsCyclic.commGroup
  let : Fintype R := Fintype.ofFinite R
  have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by rw [hR]; exact hr.one_lt)
  obtain ⟨a, ha⟩ := exists_ne (1 : R)
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hu
  have hall : IsPGroup p (R → U) := IsPGroup.of_card (n := k * Nat.card R) (by
    rw [Nat.card_fun, hk, pow_mul])
  refine ⟨PrimeAux.aug U R, inferInstance, inferInstance, hall.to_subgroup _,
    fun x y => mul_comm x y, PrimeAux.shiftAction U R, PrimeAux.shiftFree U R hu ?_,
    PrimeAux.embed U R a ha⟩
  rw [hR]
  exact (Nat.coprime_primes hp hr).mpr hne

end K1829
