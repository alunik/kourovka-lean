import K957.Statement

namespace K957

variable {x y z : Set FG} {G H : FG}

/-- The intersection of the kernels of epimorphisms to members of x. -/
def res (x : Set FG) (G : FG) : Subgroup G where
  carrier := { a | ∀ U ∈ x, ∀ f : G →* U, Function.Surjective f → f a = 1 }
  mul_mem' := by
    intro a b ha hb U u f hf
    rw [map_mul, ha U u f hf, hb U u f hf, one_mul]
  one_mem' := by intro U _ f _; exact map_one f
  inv_mem' := by
    intro a ha U u f hf
    rw [map_inv, ha U u f hf, inv_one]

instance resNormal (x : Set FG) (G : FG) : (res x G).Normal where
  conj_mem := by
    intro a ha b U u f hf
    rw [map_mul, map_mul, show f a = 1 from ha U u f hf, mul_one, map_inv, mul_inv_cancel]

theorem res_le_ker (f : G →* H) (hf : Function.Surjective f) (h : H ∈ x) :
    res x G ≤ f.ker := fun _ ha => MonoidHom.mem_ker.mpr (ha H h f hf)

theorem res_le (N : Subgroup G) [N.Normal] (h : quotient G N ∈ x) :
    res x G ≤ N := by
  rw [← QuotientGroup.ker_mk' N]
  exact res_le_ker (H := quotient G N) (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) h

theorem res_anti (h : x ⊆ y) (G : FG) : res y G ≤ res x G :=
  fun _ ha U u f hf => ha U (h u) f hf

theorem IsForm.res_quot (hx : IsForm x) (G : FG) : quotient G (res x G) ∈ x := by
  apply hx.subdirect
  intro g hg
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (res x G) g
  by_contra hn
  apply hg
  apply (QuotientGroup.eq_one_iff (N := res x G) a).mpr
  intro U u f hf
  by_contra ne
  have le := res_le_ker f hf u
  refine hn ⟨U, u, QuotientGroup.lift _ f le, ?_, ne⟩
  intro b
  obtain ⟨a', rfl⟩ := hf b
  exact ⟨QuotientGroup.mk' _ a', rfl⟩

theorem IsForm.of_ker (hx : IsForm x) (f : G →* H) (hf : Function.Surjective f)
    (h : res x G ≤ f.ker) : H ∈ x := by
  refine hx.image (G := quotient G (res x G)) (QuotientGroup.lift _ f h) ?_ (hx.res_quot G)
  intro b
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨QuotientGroup.mk' _ a, rfl⟩

theorem IsForm.quot (hx : IsForm x) {N : Subgroup G} [N.Normal]
    (h : res x G ≤ N) : quotient G N ∈ x :=
  hx.of_ker (G := G) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (h.trans_eq (QuotientGroup.ker_mk' N).symm)

theorem IsForm.of_bot (hx : IsForm x) (h : res x G = ⊥) : G ∈ x :=
  hx.of_ker (G := G) (MonoidHom.id G) Function.surjective_id (by rw [h]; exact bot_le)

theorem IsForm.inter (hx : IsForm x) (hy : IsForm y) : IsForm (x ∩ y) where
  image f hf h := ⟨hx.image f hf h.1, hy.image f hf h.2⟩
  subdirect := by
    intro E h
    constructor
    · apply hx.subdirect
      intro e he
      obtain ⟨U, u, w⟩ := h e he
      exact ⟨U, u.1, w⟩
    · apply hy.subdirect
      intro e he
      obtain ⟨U, u, w⟩ := h e he
      exact ⟨U, u.2, w⟩

theorem res_inter (hx : IsForm x) (hy : IsForm y) (G : FG) :
    res (x ∩ y) G = res x G ⊔ res y G := by
  apply le_antisymm
  · exact res_le _ ⟨hx.quot le_sup_left, hy.quot le_sup_right⟩
  · exact sup_le (res_anti Set.inter_subset_left G) (res_anti Set.inter_subset_right G)

theorem separates_inter_bot (h : Separates (x ∪ y) G) : res x G ⊓ res y G = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  change g = 1
  by_contra hn
  obtain ⟨U, u, f, hf, ne⟩ := h g hn
  rcases u with u|u
  · exact ne (hg.1 U u f hf)
  · exact ne (hg.2 U u f hf)

theorem quotient_pair (hx : IsForm x) {A B T : Subgroup G} [A.Normal] [B.Normal]
    [T.Normal] (h : A ⊓ B = T) (ha : quotient G A ∈ x) (hb : quotient G B ∈ x) :
    quotient G T ∈ x :=
  hx.quot ((le_inf (res_le A ha) (res_le B hb)).trans_eq h)

end K957
