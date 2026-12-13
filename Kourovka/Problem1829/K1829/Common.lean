import K1829.Defs

set_option autoImplicit false
namespace K1829
open Subgroup SemidirectProduct
variable {F : GClass} {G H : Type} [Group G] [Group H]

theorem Rules.trivial (h : Rules F) (G : Type) [Group G] [Subsingleton G] : F G :=
  h.iso (MulEquiv.ofBijective (1 : PUnit.{1} →* G)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩) h.one

theorem Rules.of_injective_normal (h : Rules F) (hh : F H) (f : G →* H)
    (hi : Function.Injective f) (hn : f.range.Normal) : F G :=
  h.iso (MonoidHom.ofInjective hi).symm (h.normal hh f.range hn)

theorem Rules.prod (h : Rules F) (hg : F G) (hh : F H) : F (G × H) := by
  have := h.finite hg
  have := h.finite hh
  let i := MonoidHom.inl G H
  let j := MonoidHom.inr G H
  have hi : Function.Injective i := fun _ _ he => congrArg Prod.fst he
  have hj : Function.Injective j := fun _ _ he => congrArg Prod.snd he
  refine h.join i.range j.range ?_ ?_ (h.iso (MonoidHom.ofInjective hi) hg)
    (h.iso (MonoidHom.ofInjective hj) hh) ?_
  · constructor
    rintro _ ⟨x,rfl⟩ ⟨a,b⟩
    refine ⟨a*x*a⁻¹, ?_⟩
    ext <;> simp [i]
  · constructor
    rintro _ ⟨x,rfl⟩ ⟨a,b⟩
    refine ⟨b*x*b⁻¹, ?_⟩
    ext <;> simp [j]
  · apply top_le_iff.mp
    rintro ⟨a,b⟩ _
    have e : i a * j b = (a,b) := by simp [i,j]
    exact e ▸ mul_mem_sup (show i a ∈ i.range from ⟨a,rfl⟩) (show j b ∈ j.range from ⟨b,rfl⟩)

theorem Abnormal.comap {A : Subgroup H} (ha : Abnormal A) (f : G →* H)
    (hs : Function.Surjective f) : Abnormal (A.comap f) := by
  intro g K hk ht
  have hg : f g ∈ K.map f := by
    apply ha
    · intro a h
      obtain ⟨x,rfl⟩ := hs a
      exact ⟨x,hk h,rfl⟩
    · intro a h
      obtain ⟨x,rfl⟩ := hs a
      exact ⟨_,ht x h, by simp⟩
  obtain ⟨u,hu,he⟩ := hg
  have : u⁻¹ * g ∈ K := hk (show f (u⁻¹ * g) ∈ A by simp [he])
  simpa using K.mul_mem hu this

theorem abnormal_normalizer [Finite G] {p : ℕ} (hp : p.Prime)
    (S N : Subgroup G) (hn : N.Normal) (hs : S ≤ N)
    (hS : IsPGroup p S) (hi : ¬ p ∣ S.relIndex N) : Abnormal (Subgroup.normalizer (S : Set G)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro g H hH hg
  let J := H ⊓ N
  have l : S ≤ J := le_inf (le_normalizer.trans hH) hs
  let T := S.map (MulAut.conj g).toMonoidHom
  have lt : T ≤ J := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hg x (le_normalizer hx), hn.conj_mem x (hs hx) g⟩
  have i : ¬p ∣ S.relIndex J :=
    fun h => hi (by rw [← relIndex_mul_relIndex S J N l inf_le_right]; exact dvd_mul_of_dvd_left h _)
  have es := S.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  have ie : T.relIndex J = S.relIndex J := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S.subgroupOf J))
    change (T.subgroupOf J).index * _ = (S.subgroupOf J).index * _
    have he := Nat.card_congr (((subgroupOfEquivOfLe l).trans es).trans
      (subgroupOfEquivOfLe lt).symm).toEquiv
    conv_lhs => rw [he]
    rw [index_mul_card, index_mul_card]
  let P : Sylow p J := (hS.of_equiv (subgroupOfEquivOfLe l).symm).toSylow i
  let R : Sylow p J := ((hS.of_equiv es).of_equiv (subgroupOfEquivOfLe lt).symm).toSylow
    (show ¬p ∣ T.relIndex J by rwa [ie])
  obtain ⟨t,ht⟩ := MulAction.exists_smul_eq J R P
  have hn' : (t : G) * g ∈ normalizer (S : Set G) := by
    apply mem_normalizer_fintype
    intro x hx
    let y : J := ⟨g*x*g⁻¹, lt (show g*x*g⁻¹ ∈ T from ⟨x,hx,rfl⟩)⟩
    have hy : y ∈ R := show g*x*g⁻¹ ∈ T from ⟨x,hx,rfl⟩
    have hty : t * y * t⁻¹ ∈ P := by rw [← ht]; exact ⟨y,hy,rfl⟩
    change (t : G) * (g*x*g⁻¹) * (t : G)⁻¹ ∈ S at hty
    change ((t : G) * g) * x * ((t : G) * g)⁻¹ ∈ S
    simpa only [mul_inv_rev, mul_assoc] using hty
  simpa using H.mul_mem (H.inv_mem t.property.1) (hH hn')

theorem abnormal_sylow [Finite G] {p : ℕ} (hp : p.Prime)
    (S : Subgroup G) (hS : IsPGroup p S) (hi : ¬ p ∣ S.index) :
    Abnormal (Subgroup.normalizer (S : Set G)) :=
  abnormal_normalizer hp S ⊤ inferInstance le_top hS (by rwa [relIndex_top_right])

theorem normalizer_inr_iff {φ : H →* MulAut G} (x : G ⋊[φ] H) :
  x ∈ Subgroup.normalizer ((SemidirectProduct.inr : H →* G ⋊[φ] H).range : Set (G ⋊[φ] H)) ↔
    ∀ u : H, φ u x.left = x.left := by
  let L := (inr : H →* G ⋊[φ] H).range
  have hx : (inr x.right : G ⋊[φ] H) ∈ normalizer (L : Set _) :=
    le_normalizer (show _ ∈ L from ⟨_,rfl⟩)
  have eq : x ∈ normalizer (L : Set _) ↔ (inl x.left : G ⋊[φ] H) ∈ normalizer (L : Set _) := by
    have he := (normalizer (L : Set (G ⋊[φ] H))).mul_mem_cancel_right (y := inl x.left) hx
    rwa [inl_left_mul_inr_right] at he
  rw [eq, mem_normalizer_iff]
  constructor
  · intro hm u
    obtain ⟨v,hv⟩ := (hm (inr u)).mp ⟨u,rfl⟩
    have ht := congrArg SemidirectProduct.left hv
    simp at ht
    exact inv_inj.mp (eq_inv_of_mul_eq_one_right ht.symm)
  · intro h a
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨u, ?_⟩
      ext <;> simp [h]
    · rintro ⟨u,hu⟩
      have e : (inr u : G ⋊[φ] H) = inl x.left * inr u * (inl x.left)⁻¹ := by
        ext <;> simp [h]
      exact ⟨u, mul_left_cancel (mul_right_cancel (e.symm.trans hu))⟩
end K1829
