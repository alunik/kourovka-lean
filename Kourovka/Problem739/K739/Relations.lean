import K739.Defs

noncomputable section
open Equiv

namespace K739

/-! Crossed homomorphisms are the translation coordinates of lifts to the
semidirect product of arrays by permutations. -/

private def onArrays (X : Type) : Perm X →* MulAut (Multiplicative (V X)) where
  toFun g :=
    { toFun v := Multiplicative.ofAdd (act g v.toAdd)
      invFun v := Multiplicative.ofAdd (act g⁻¹ v.toAdd)
      left_inv v := by
        change Multiplicative.ofAdd (act g⁻¹ (act g v.toAdd)) = v
        rw [← act_mul, inv_mul_cancel, act_one]
        rfl
      right_inv v := by
        change Multiplicative.ofAdd (act g (act g⁻¹ v.toAdd)) = v
        rw [← act_mul, mul_inv_cancel, act_one]
        rfl
      map_mul' _ _ := rfl }
  map_one' := by apply MulEquiv.ext; intro; rfl
  map_mul' _ _ := by apply MulEquiv.ext; intro; rfl

private abbrev Aff (X : Type) := Multiplicative (V X) ⋊[onArrays X] Perm X

variable {X : Type}

private def translation (u : Aff X) : V X := u.left.toAdd

private theorem tr_mul (u v : Aff X) :
    translation (u * v) = translation u + act u.right (translation v) := rfl

private theorem right_pow (u : Aff X) (k : ℕ) : (u ^ k).right = u.right ^ k :=
  map_pow SemidirectProduct.rightHom u k

private theorem tr_pow_zero {u : Aff X} (h : translation u = 0) (k : ℕ) :
    translation (u ^ k) = 0 := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, tr_mul, ih, h, act_zero, zero_add]

private theorem tr_sq (u : Aff X) :
    translation (u ^ 2) = translation u + act u.right (translation u) := by
  rw [sq, tr_mul]

private theorem tr_cube (u : Aff X) :
    translation (u ^ 3) = translation u + act u.right (translation u) +
      act (u.right ^ 2) (translation u) := by
  rw [pow_succ, tr_mul, tr_sq, right_pow]

/-- The translation coordinates of all four relators, after the first generator
has been normalized. -/
private theorem tr_rels (p s t : ℕ) (F : FreeGroup Bool →* Aff X)
    (ha : translation (F (FreeGroup.of false)) = 0) :
    (∀ r ∈ rels p s t, translation (F r) = 0) ↔
      Rows (F (FreeGroup.of false)).right (F (FreeGroup.of true)).right s t
        (translation (F (FreeGroup.of true))) := by
  simp only [rels, Set.forall_mem_insert, Set.forall_mem_singleton, map_pow, map_mul,
    tr_pow_zero ha, tr_sq, tr_cube, tr_mul, ha, act_zero, zero_add, add_zero,
    SemidirectProduct.mul_right, right_pow, Rows, true_and]

private def graph {G : Type} [Group G] (q : G →* Perm X) (c : G → V X)
    (hc : Cross q c) : G →* Aff X where
  toFun g := ⟨Multiplicative.ofAdd (c g), q g⟩
  map_one' := by
    have h := hc 1 1
    rw [one_mul, map_one, act_one] at h
    have he : c 1 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd he) (map_one q)
  map_mul' g h := SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hc g h)) (map_mul q g h)

variable {p s t : ℕ}

theorem cross_ext (q : Pres p s t →* Perm X) {c d : Pres p s t → V X}
    (hc : Cross q c) (hd : Cross q d)
    (ha : c (PresentedGroup.of false) = d (PresentedGroup.of false))
    (hb : c (PresentedGroup.of true) = d (PresentedGroup.of true)) : c = d := by
  have h : graph q c hc = graph q d hd := by
    apply PresentedGroup.ext
    intro i
    cases i
    · exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd ha) rfl
    · exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd hb) rfl
  funext g
  exact congrArg translation (DFunLike.congr_fun h g)

theorem rows_iff (q : Pres p s t →* Perm X) (y : V X) :
    Rows (q (PresentedGroup.of false)) (q (PresentedGroup.of true)) s t y ↔
    ∃ c : Pres p s t → V X, Cross q c ∧ c (PresentedGroup.of false) = 0 ∧
      c (PresentedGroup.of true) = y := by
  constructor
  · intro hy
    let f : Bool → Aff X := fun i =>
      ⟨Multiplicative.ofAdd (if i then y else 0), q (PresentedGroup.of i)⟩
    let F : FreeGroup Bool →* Aff X := FreeGroup.lift f
    have hF (i : Bool) : F (FreeGroup.of i) = f i := FreeGroup.lift_apply_of
    have hright : SemidirectProduct.rightHom.comp F = q.comp (PresentedGroup.mk (rels p s t)) := by
      apply FreeGroup.ext_hom
      intro i
      rw [MonoidHom.comp_apply, hF]
      rfl
    have htr := (tr_rels p s t F (by rw [hF]; rfl)).2 (by rw [hF, hF]; exact hy)
    have hrel : ∀ r ∈ rels p s t, F r = 1 := by
      intro r hr
      refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd (htr r hr)) ?_
      change (SemidirectProduct.rightHom.comp F) r = 1
      rw [hright, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]
    let L : Pres p s t →* Aff X := PresentedGroup.toGroup (f := f) hrel
    have hL (i : Bool) : L (PresentedGroup.of i) = f i := PresentedGroup.toGroup.of hrel
    have hq : SemidirectProduct.rightHom.comp L = q := by
      apply PresentedGroup.ext
      intro i
      rw [MonoidHom.comp_apply, hL]
      rfl
    refine ⟨fun g => translation (L g), ?_, ?_, ?_⟩
    · intro g h
      have hg : (L g).right = q g := DFunLike.congr_fun hq g
      change translation (L (g * h)) = translation (L g) + act (q g) (translation (L h))
      rw [map_mul, tr_mul, hg]
    · exact congrArg translation (hL false)
    · exact congrArg translation (hL true)
  · rintro ⟨c, hc, ha, hb⟩
    let F := (graph q c hc).comp (PresentedGroup.mk (rels p s t))
    have htr : ∀ r ∈ rels p s t, translation (F r) = 0 := by
      intro r hr
      rw [show F r = 1 from (congrArg (graph q c hc) (PresentedGroup.one_of_mem hr)).trans
        (map_one _)]
      rfl
    rw [← hb]
    exact (tr_rels p s t F ha).1 htr

end K739
