import K914.CoprimeNorm

/-! The minimal abelian case of the factorized stabilizer lemma. -/

namespace K914.Coprime

variable {P W : Type*} [Group P] [Group W]

/-- An invariant subgroup for the given action. -/
def Stable (ρ : P →* MulAut W) (N : Subgroup W) : Prop :=
  ∀ g : P, ∀ w ∈ N, ρ g w ∈ N

/-- Every point fixed by a product is fixed by both factors. -/
def Split (X Y : Subgroup P) (ρ : P →* MulAut W) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ w : W, ρ (x*y) w = w → ρ x w = w ∧ ρ y w = w

/-- In a group action this condition is symmetric even if the actions do not commute. -/
lemma Split.symm {X Y : Subgroup P} {ρ : P →* MulAut W} (hs : Split X Y ρ) :
    Split Y X ρ := by
  intro y hy x hx w h
  rw [map_mul, MulAut.mul_apply] at h
  have h' := hs x hx y hy (ρ x w) (by rw [map_mul, MulAut.mul_apply, h])
  have hx' := (ρ x).injective h'.1
  exact ⟨by rwa [hx'] at h, hx'⟩

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
private lemma smaller_power {G : Type*} [Group G] (z : G) (hne : z ≠ 1) (k : ℕ)
    (hk : z ^ p ^ k = 1) : ∃ m : ℕ, z ^ m ≠ 1 ∧ (z ^ m) ^ p = 1 := by
  induction k with
  | zero => simp [hne] at hk
  | succ k ih =>
    by_cases h : z ^ p ^ k = 1
    · exact ih h
    exact ⟨p^k, h, by rwa [← pow_mul, ← pow_succ]⟩

private lemma central_element [Finite P] (hP : IsPGroup p P)
    (ρ : P →* MulAut W) (h : ∃ x, ρ x ≠ 1) :
    ∃ z : P, ρ z ≠ 1 ∧ ∀ g : P, Commute (ρ z) (ρ g) := by
  obtain ⟨x, hx⟩ := h
  have : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  have : Nontrivial ρ.range := ⟨ρ.rangeRestrict x, 1, fun e => hx (congrArg Subtype.val e)⟩
  have hR := hP.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have := hR.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center ρ.range)
  obtain ⟨z', hz'⟩ := ρ.rangeRestrict_surjective z.val
  refine ⟨z', ?_, ?_⟩
  · intro h1
    apply hz
    apply Subtype.ext
    change z.val = 1
    rw [← hz']
    exact Subtype.ext h1
  · intro g
    have he := (Subgroup.mem_center_iff.mp z.property (ρ.rangeRestrict g)).symm
    rw [← hz'] at he
    exact congrArg Subtype.val he

private lemma central_left (X Y : Subgroup P)
    (hX : ∀ x ∈ X, ∀ x' ∈ X, Commute x x')
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, Commute y y')
    (hf : ∀ g : P, ∃ x ∈ X, ∃ y ∈ Y, g = x*y)
    (ρ : P →* MulAut W) {x y : P} (hx : x ∈ X) (hy : y ∈ Y)
    (hz : ∀ g, Commute (ρ (x*y)) (ρ g)) :
    ∀ g, Commute (ρ x) (ρ g) := by
  intro g
  obtain ⟨a, ha, b, hb, rfl⟩ := hf g
  rw [map_mul]
  apply Commute.mul_right ((hX x hx a ha).map ρ)
  apply mul_right_cancel (b := ρ y)
  rw [mul_assoc, ((hY y hy b hb).map ρ).eq.symm, ← mul_assoc, ← map_mul,
      (hz b).eq, map_mul, mul_assoc]

private lemma fixed_central {ρ : P →* MulAut W}
    (hirr : ∀ N, Stable ρ N → N = ⊥ ∨ N = ⊤)
    {z : P} (hz : ρ z ≠ 1) (hc : ∀ g, Commute (ρ z) (ρ g)) :
    ∀ w, ρ z w = w → w = 1 := by
  let F := (ρ z).toMonoidHom.eqLocus (1 : MulAut W).toMonoidHom
  have hs : Stable ρ F := by
    intro g w hw
    change ρ z w = w at hw
    change ρ z (ρ g w) = ρ g w
    rw [← MulAut.mul_apply, (hc g).eq, MulAut.mul_apply, hw]
  rcases hirr F hs with h | h
  · intro w hw
    have hw' : w ∈ F := hw
    rw [h] at hw'
    exact hw'
  · exfalso
    apply hz
    apply MulEquiv.ext
    intro w
    have hw : w ∈ F := h ▸ Subgroup.mem_top w
    exact hw


section Abelian

variable {V : Type*} [CommGroup V] [Finite V]

private lemma central_obstruction (hP : IsPGroup p P) (hV : ¬ p ∣ Nat.card V)
    (X Y : Subgroup P) (ρ : P →* MulAut V)
    (hs : Split X Y ρ) (hirr : ∀ N, Stable ρ N → N = ⊥ ∨ N = ⊤)
    (x : P) (hx : x ∈ X) (hxn : ρ x ≠ 1) (hc : ∀ g, Commute (ρ x) (ρ g))
    (y : P) (hy : y ∈ Y) (hyn : ρ y ≠ 1) : False := by
  obtain ⟨k, hk⟩ := isPGroup_iff_pow_pow_eq_one.mp hP x
  obtain ⟨l, hl⟩ := isPGroup_iff_pow_pow_eq_one.mp hP y
  obtain ⟨m, hm, hm'⟩ := smaller_power (p := p) (ρ x) hxn k
    (by rw [← map_pow, hk, map_one])
  obtain ⟨n, hn, hn'⟩ := smaller_power (p := p) (ρ y) hyn l
    (by rw [← map_pow, hl, map_one])
  rw [← map_pow] at hm hm' hn hn'
  have hc' : ∀ g, Commute (ρ (x^m)) (ρ g) := by
    intro g
    rw [map_pow]
    exact (hc g).pow_left _
  apply hn
  apply norm_obstruction hV _ _ hm' hn' (hc' _) (fixed_central hirr hm hc')
  intro i w h
  rw [← map_pow, ← map_mul] at h
  rw [← map_pow]
  exact (hs _ (X.pow_mem (X.pow_mem hx m) i) _ (Y.pow_mem hy n) w h).1

lemma abelian_action [Finite P] (hP : IsPGroup p P) (hV : ¬ p ∣ Nat.card V)
    (X Y : Subgroup P)
    (hX : ∀ x ∈ X, ∀ x' ∈ X, Commute x x')
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, Commute y y')
    (hf : ∀ g : P, ∃ x ∈ X, ∃ y ∈ Y, g = x*y)
    (ρ : P →* MulAut V) (hs : Split X Y ρ)
    (hirr : ∀ N, Stable ρ N → N = ⊥ ∨ N = ⊤)
    (g h : P) : Commute (ρ g) (ρ h) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hf g
  obtain ⟨c, hc, d, hd, rfl⟩ := hf h
  rw [map_mul, map_mul]
  by_cases hx : ∀ x ∈ X, ρ x = 1
  · rw [hx a ha, hx c hc, one_mul, one_mul]
    exact (hY b hb d hd).map ρ
  by_cases hy : ∀ y ∈ Y, ρ y = 1
  · rw [hy b hb, hy d hd, mul_one, mul_one]
    exact (hX a ha c hc).map ρ
  obtain ⟨u, hu⟩ := not_forall.mp hx
  obtain ⟨v, hv⟩ := not_forall.mp hy
  obtain ⟨hu, hun⟩ := not_imp.mp hu
  obtain ⟨hv, hvn⟩ := not_imp.mp hv
  obtain ⟨z, hn, hz⟩ := central_element hP ρ ⟨u, hun⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := hf z
  exfalso
  by_cases h : ρ x = 1
  · simp only [map_mul, h, one_mul] at hn hz
    exact central_obstruction hP hV Y X ρ hs.symm hirr y hy hn hz u hu hun
  · exact central_obstruction hP hV X Y ρ hs hirr x hx h
      (central_left X Y hX hY hf ρ hx hy hz) v hv hvn

end Abelian

end K914.Coprime
