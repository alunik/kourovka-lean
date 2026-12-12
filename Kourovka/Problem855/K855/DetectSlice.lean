import K855.DetectFG

noncomputable section
namespace K855.RestrictedWreath
universe u
open scoped Classical
variable {X T U Y : Type u} [Group X] [Group T] [Group U] [Group Y]

/-- Elements of the kernel whose top lies in R. -/
def domain (f : ↥(RestrictedWreath X T) →* Y) (R : Subgroup T) :
    Subgroup ↥(RestrictedWreath X T) :=
  f.ker ⊓ R.comap (proj X T)

/-- Restrict to the R-slice. The domain restriction makes this map multiplicative. -/
def slice (f : ↥(RestrictedWreath X T) →* Y) (R : Subgroup T) :
    ↥(domain f R) →* ↥(RestrictedWreath X R) where
  toFun w := ⟨⟨fun r => w.val.val.left r.val, ⟨w.val.val.right, w.property.2⟩⟩, by
    have h := mem_restrictedWreath.mp w.val.property
    exact h.preimage (f := R.subtype) R.subtype_injective.injOn⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem slice_onto (f : ↥(RestrictedWreath X T) →* Y) (R : Subgroup T)
    (ht : ∀ r ∈ R, f (top X T r) = 1) (s : T) (hs : s ∉ R) (hk : f (top X T s) = 1) :
    Function.Surjective (slice f R) := by
  rw [← MonoidHom.range_eq_top]
  apply generated
  · intro r
    exact ⟨⟨top X T r.val, ht r.val r.property, r.property⟩, rfl⟩
  · intro x
    let d := bulb (1 : T) x * (bulb s x)⁻¹
    have eq : f (bulb s x) = f (bulb (1 : T) x) := by
      have e := congrArg f (shift_bulb s (1 : T) x)
      simpa [map_mul, hk] using e.symm
    have hd : d ∈ domain f R := by
      constructor
      · change f d = 1
        simp [d, eq]
      · change d.val.right ∈ R
        simp [d]
    refine ⟨⟨d, hd⟩, ?_⟩
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext r
      have hr : r.val ≠ s := fun e => hs (e ▸ r.property)
      change d.val.left r.val = (bulb (1 : R) x).val.left r
      have hr1 : r.val = 1 ↔ r = 1 := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
      simp [d, hr, hr1]
    · apply Subtype.ext
      change d.val.right = (1 : T)
      simp [d]

/-- If the kernel meets both copies, a subgroup of it maps onto a restricted wreath
product with nontrivial top. -/
theorem two_copy (f : ↥(RestrictedWreath X (U × U)) →* Y)
    (hsplit : ∀ (T : Type u) [Group T] [Nontrivial T],
      ∀ (H : Subgroup ↥(RestrictedWreath X (U × U))), H ≤ f.ker →
        ∀ g : H →* ↥(RestrictedWreath X T), ¬ Function.Surjective g) :
    ∃ g : U →* Y, Function.Injective g := by
  let p := f.comp (top X (U × U))
  let l := p.comp (MonoidHom.inl U U)
  let r := p.comp (MonoidHom.inr U U)
  rcases l.ker.bot_or_exists_ne_one with hl | ⟨a, ha, hna⟩
  · exact ⟨l, l.ker_eq_bot_iff.mp hl⟩
  rcases r.ker.bot_or_exists_ne_one with hr | ⟨b, hb, hnb⟩
  · exact ⟨r, r.ker_eq_bot_iff.mp hr⟩
  let R := l.ker.map (MonoidHom.inl U U)
  have hR : Nontrivial R := R.nontrivial_iff_exists_ne_one.mpr
    ⟨(a, 1), ⟨a, ha, rfl⟩, fun h => hna (congrArg Prod.fst h)⟩
  exfalso
  apply hsplit R (domain f R) inf_le_left (slice f R)
  refine slice_onto f R ?_ (1, b) ?_ hb
  · rintro _ ⟨t, ht, rfl⟩
    exact ht
  · rintro ⟨t, _, he⟩
    exact hnb (congrArg Prod.snd he.symm)

end K855.RestrictedWreath
