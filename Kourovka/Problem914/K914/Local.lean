import K914.Base

/-! # Locally finite π-groups and their radical

The extension argument restricts to a finitely generated subgroup, then uses
Schreier's lemma in its finite-index kernel. -/

set_option autoImplicit false

namespace K914

universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F]
variable {π : Set ℕ} {H K : Subgroup G} {x : G}

theorem PiElem.map (h : PiElem π x) (f : G →* F) : PiElem π (f x) := by
  refine ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf x, h.1.orderOf_pos, ?_⟩, ?_⟩
  · rw [← map_pow, pow_orderOf_eq_one, map_one]
  · intro p hp hd
    exact h.2 p hp (hd.trans (orderOf_map_dvd _ _))

theorem PiElem.of_map (f : G →* F) (hf : Function.Injective f)
    (h : PiElem π (f x)) : PiElem π x := by
  refine ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf (f x), h.1.orderOf_pos, ?_⟩, ?_⟩
  · rw [orderOf_injective f hf, pow_orderOf_eq_one]
  · intro p hp hd
    exact h.2 p hp (by rw [orderOf_injective f hf]; exact hd)

theorem piElem_one (π : Set ℕ) (G : Type u) [Group G] : PiElem π (1 : G) := by
  refine ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, one_pow _⟩, ?_⟩
  intro p hp hd
  rw [orderOf_one, Nat.dvd_one] at hd
  exact (hp.ne_one hd).elim

theorem LocalPi.mono (h : LocalPi π K) (hle : H ≤ K) : LocalPi π H := by
  intro s hs hsub
  exact h s hs (fun _ hx => hle (hsub hx))

theorem LocalPi.elem (h : LocalPi π H) (hx : x ∈ H) : PiElem π x :=
  (h {x} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hx)).2 x
    (Subgroup.subset_closure (Set.mem_singleton x))

theorem LocalPi.map (h : LocalPi π H) (f : G →* F) : LocalPi π (H.map f) := by
  intro s hs hsub
  obtain ⟨t, ht, htf, rfl⟩ := hs.exists_subset_finite_image_eq
    (show s ⊆ f '' (H : Set G) from hsub)
  rw [← MonoidHom.map_closure]
  obtain ⟨hfin, he⟩ := h t htf ht
  constructor
  · apply Set.finite_coe_iff.mpr
    rw [Subgroup.coe_map]
    exact (Set.finite_coe_iff.mp hfin).image f
  · rintro _ ⟨x, hx, rfl⟩
    exact (he x hx).map f

theorem LocalPi.comap_of_injective {L : Subgroup F} (h : LocalPi π L)
    (f : G →* F) (hf : Function.Injective f) : LocalPi π (L.comap f) := by
  intro s hs hsub
  obtain ⟨hfin, he⟩ := h (f '' s) (hs.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub hx)
  rw [← MonoidHom.map_closure] at hfin he
  constructor
  · apply Set.finite_coe_iff.mpr
    exact (Set.finite_coe_iff.mp hfin).of_finite_image hf.injOn
  · intro x hx
    exact PiElem.of_map f hf (he _ ⟨x, hx, rfl⟩)

theorem LocalPi.top (h : LocalPi π H) : LocalPi π (⊤ : Subgroup H) :=
  (h.comap_of_injective H.subtype H.subtype_injective).mono (fun x _ => x.property)

theorem LocalPi.finite (h : LocalPi π H) [Group.FG H] : Finite H := by
  obtain ⟨s, he, hs⟩ := (Subgroup.fg_iff H).mp ((Group.fg_iff_subgroup_fg H).mp inferInstance)
  have hsub := (Subgroup.closure_le H).mp he.le
  exact he ▸ (h s hs hsub).1

theorem localPi_of_isMulCommutative (H : Subgroup G) [IsMulCommutative H]
    (h : ∀ x ∈ H, PiElem π x) : LocalPi π H := by
  intro s hs hsub
  have hle := (Subgroup.closure_le H).mpr hsub
  refine ⟨?_, fun x hx => h x (hle hx)⟩
  let : Finite s := hs
  let : CommGroup (Subgroup.closure s) :=
    { (inferInstance : Group (Subgroup.closure s)) with
      mul_comm := fun a b => Subtype.ext (show (a : G) * (b : G) = (b : G) * (a : G) from
        congrArg Subtype.val (mul_comm' (⟨a.val, hle a.property⟩ : H)
          (⟨b.val, hle b.property⟩ : H))) }
  apply CommGroup.finite_of_fg_isMulTorsion
  intro y
  exact (PiElem.of_map (Subgroup.closure s).subtype (Subgroup.closure s).subtype_injective
    (h y (hle y.property)) (x := y)).1

theorem localPi_bot (π : Set ℕ) (G : Type u) [Group G] : LocalPi π (⊥ : Subgroup G) := by
  apply localPi_of_isMulCommutative
  intro x hx
  rw [Subgroup.mem_bot.mp hx]
  exact piElem_one π G

theorem LocalPi.comap {L : Subgroup F} (h : LocalPi π L) (f : G →* F)
    (hk : LocalPi π f.ker) : LocalPi π (L.comap f) := by
  intro s hs hsub
  have hle := (Subgroup.closure_le (L.comap f)).mpr hsub
  constructor
  · let S := Subgroup.closure s
    let g := f.comp S.subtype
    have hfg : Finite g.range := by
      change Finite (f.comp S.subtype).range
      rw [MonoidHom.range_comp, Subgroup.range_subtype, MonoidHom.map_closure]
      exact (h (f '' s) (hs.image _) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hsub hx)).1
    let : Finite s := hs
    let : Group.FG S := Group.closure_finite_fg s
    let : g.ker.FiniteIndex := Subgroup.finiteIndex_ker g
    let : Group.FG g.ker := Subgroup.fg_of_index_ne_zero g.ker
    have hkg : LocalPi π g.ker :=
      (hk.comap_of_injective S.subtype S.subtype_injective).mono (fun _ hx => hx)
    exact g.finite_iff_finite_ker_range.mpr ⟨hkg.finite, hfg⟩
  · intro y hy
    have hyf : PiElem π (f y) := h.elem (hle hy)
    have hyk : PiElem π (y ^ orderOf (f y)) := hk.elem (by
      rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one])
    have heq : y ^ (orderOf (f y) * orderOf (y ^ orderOf (f y))) = 1 := by
      rw [pow_mul, pow_orderOf_eq_one]
    refine ⟨isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_, Nat.mul_pos hyf.1.orderOf_pos hyk.1.orderOf_pos, heq⟩, ?_⟩
    intro p hp hd
    exact (hp.dvd_mul.mp (hd.trans (orderOf_dvd_of_pow_eq_one heq))).elim
      (hyf.2 p hp) (hyk.2 p hp)

theorem localPi_of_ker_range (f : G →* F) (hk : LocalPi π f.ker)
    (hr : LocalPi π f.range) : LocalPi π (⊤ : Subgroup G) :=
  (hr.comap f hk).mono (fun x _ => ⟨x, rfl⟩)

theorem LocalPi.sup (h : LocalPi π H) (k : LocalPi π K) [K.Normal] :
    LocalPi π (H ⊔ K) := by
  let f := QuotientGroup.mk' K
  have he : f.ker = K := QuotientGroup.ker_mk' K
  apply ((h.map f).comap f (by rw [he]; exact k)).mono
  refine sup_le (Subgroup.le_comap_map f H) ?_
  intro x hx
  change f x ∈ H.map f
  have hm : x ∈ f.ker := he.symm ▸ hx
  rw [MonoidHom.mem_ker.mp hm]
  exact Subgroup.one_mem _

/-- The union of the normal locally finite π-subgroups. -/
def radical (π : Set ℕ) (G : Type u) [Group G] : Subgroup G where
  carrier := {x | ∃ H : Subgroup G, H.Normal ∧ LocalPi π H ∧ x ∈ H}
  one_mem' := ⟨⊥, inferInstance, localPi_bot π G, Subgroup.one_mem _⟩
  inv_mem' := by
    rintro x ⟨H, hn, h, hx⟩
    exact ⟨H, hn, h, H.inv_mem hx⟩
  mul_mem' := by
    rintro x y ⟨H, hn, h, hx⟩ ⟨K, kn, k, hy⟩
    exact ⟨H ⊔ K, inferInstance, h.sup k,
      (H ⊔ K).mul_mem ((le_sup_left : H ≤ H ⊔ K) hx) ((le_sup_right : K ≤ H ⊔ K) hy)⟩

instance radical_normal (π : Set ℕ) (G : Type u) [Group G] :
    (radical π G).Normal where
  conj_mem := by
    rintro x ⟨H, hn, h, hx⟩ g
    exact ⟨H, hn, h, hn.conj_mem x hx g⟩

theorem LocalPi.le_radical (h : LocalPi π H) [H.Normal] : H ≤ radical π G :=
  fun _ hx => ⟨H, inferInstance, h, hx⟩

theorem localPi_radical (π : Set ℕ) (G : Type u) [Group G] :
    LocalPi π (radical π G) := by
  intro s hs hsub
  have hex : ∃ H : Subgroup G, H.Normal ∧ LocalPi π H ∧ s ⊆ H := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨⊥, inferInstance, localPi_bot π G, Set.empty_subset _⟩
    | @insert a s _ _ ih =>
      obtain ⟨ha, hs⟩ := Set.insert_subset_iff.mp hsub
      obtain ⟨H, hn, h, hx⟩ := ih hs
      obtain ⟨K, kn, k, hy⟩ := ha
      refine ⟨H ⊔ K, inferInstance, h.sup k, Set.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
      · exact (le_sup_right : K ≤ H ⊔ K) hy
      · exact fun _ hm => (le_sup_left : H ≤ H ⊔ K) (hx hm)
  obtain ⟨_, _, h, hle⟩ := hex
  exact h s hs hle

theorem quotient_radical (π : Set ℕ) (G : Type u) [Group G]
    (H : Subgroup (G ⧸ radical π G)) [H.Normal] (h : LocalPi π H) : H = ⊥ := by
  let f := QuotientGroup.mk' (radical π G)
  have he : f.ker = radical π G := QuotientGroup.ker_mk' _
  have hle := (h.comap f (by rw [he]; exact localPi_radical π G)).le_radical
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (radical π G) x
  have hy : y ∈ f.ker := by rw [he]; exact hle hx
  exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp hy)

end K914
