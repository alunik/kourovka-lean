import Mathlib

namespace K814

def R {G : Type} [Group G] (x y : G) : Prop :=
  ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Subgroup.normalClosure ({y} : Set G)

def Small {G : Type} [Group G] (x : G) : Prop :=
  ∃ S : Set G, S.Countable ∧ ∀ y, R x y → ∃ z ∈ S, R y z ∧ R z y

structure Laws (G : Type) [Group G] : Prop where
  refl : ∀ x : G, R x x
  trans : ∀ {x y z : G}, R x y → R y z → R x z
  total : ∀ x y : G, R x y ∨ R y x
  mul : ∀ {x y z : G}, R x z → R y z → R (x * y) z
  inv : ∀ x : G, R x⁻¹ x
  bot : ∀ x : G, R 1 x

variable {G H : Type} [Group G] [Group H]

theorem R_push (f : G →* H) {x y : G} (h : R x y) : R (f x) (f y) := by
  obtain ⟨n, hn, hmem⟩ := h
  refine ⟨n, hn, ?_⟩
  have hm := Subgroup.comap_normalClosure_image_ge ({y} : Set G) f hmem
  rwa [Subgroup.mem_comap, Set.image_singleton, map_pow] at hm

theorem R_map (e : G ≃* H) (x y : G) : R (e x) (e y) ↔ R x y := by
  constructor
  · intro h
    simpa using R_push e.symm.toMonoidHom h
  · exact R_push e.toMonoidHom

theorem Small.pull (e : G ≃* H) {x : G} (h : Small (e x)) : Small x := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨e.symm '' S, hS.image _, ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz, hzy⟩ := h (e y) ((R_map e x y).mpr hy)
  refine ⟨e.symm z, ⟨z, hz, rfl⟩, ?_, ?_⟩
  · simpa using (R_map e.symm (e y) z).mpr hyz
  · simpa using (R_map e.symm z (e y)).mpr hzy

theorem cut (l : Laws G) (a b : G) (ha : a ≠ 1) (hb : b ≠ 1)
    (hna : ¬Small a) (hsb : Small b) :
    ∃ N : Subgroup G, N ≠ ⊥ ∧ N ≠ ⊤ ∧ N.Characteristic := by
  have down : ∀ {x y : G}, R x y → ¬ Small y → ¬ Small x := by
    rintro x y hxy hy ⟨S, hS, cover⟩
    exact hy ⟨S, hS, fun z hz => cover z (l.trans hxy hz)⟩
  have large : ∀ {x : G}, x = 1 ∨ ¬ Small x → ¬ Small x := by
    rintro x (rfl | h)
    · exact down (l.bot a) hna
    · exact h
  let N : Subgroup G := {
    carrier := {x | x = 1 ∨ ¬ Small x}
    one_mem' := Or.inl rfl
    mul_mem' := by
      intro x y hx hy
      apply Or.inr
      rcases l.total x y with h | h
      · exact down (l.mul h (l.refl y)) (large hy)
      · exact down (l.mul (l.refl x) h) (large hx)
    inv_mem' := fun {x} hx => Or.inr (down (l.inv x) (large hx)) }
  refine ⟨N, ?_, ?_, Subgroup.characteristic_iff_le_comap.mpr ?_⟩
  · intro hN
    have h : a ∈ N := Or.inr hna
    rw [hN, Subgroup.mem_bot] at h
    exact ha h
  · intro hN
    have h : b ∈ N := hN.symm ▸ (Subgroup.mem_top b)
    exact (Or.resolve_left h hb) hsb
  · intro e x hx
    change e x = 1 ∨ ¬ Small (e x)
    exact Or.inr (fun h => large hx (Small.pull e h))

end K814
