import K629.Base

set_option autoImplicit false
noncomputable section

namespace K629

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

namespace Plane

/-- The additive map with the given two columns. -/
def cols (x y : V) : V →+ V where
  toFun v := v.1 • x + v.2 • y
  map_zero' := by simp
  map_add' := by
    intro v w
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel

theorem det_cols (x y v w : V) :
    ω (cols x y v) (cols x y w) = ω x y * ω v w := by
  simp [cols, ω, smul_eq_mul]
  ring

theorem cols_bij {x y : V} (h : ω x y ≠ 0) : Function.Bijective (cols x y) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro v w hv
  have H (u : V) : ω v u = ω w u := by
    apply mul_left_cancel₀ h
    rw [← det_cols, ← det_cols, hv]
  exact Prod.ext (by simpa [ω, e2] using H e2) (by simpa [ω, e1] using H e1)

theorem signed_ne {a : F} (ha : a = 1 ∨ a = -1) : a ≠ 0 := by
  rcases ha with h | h <;> simp [h]

def frame (x y : V) (h : ω x y = 1 ∨ ω x y = -1) : B :=
  ⟨AddEquiv.ofBijective (cols x y) (cols_bij (signed_ne h)), by
    rcases h with h|h
    · left
      intro u v
      exact (det_cols x y u v).trans (by rw [h, one_mul])
    · right
      intro u v
      exact (det_cols x y u v).trans (by rw [h, neg_one_mul])⟩

@[simp] theorem frame_e1 (x y : V) (h) : (frame x y h).val e1 = x := by
  change cols x y e1 = x
  simp [cols, e1]

@[simp] theorem frame_e2 (x y : V) (h) : (frame x y h).val e2 = y := by
  change cols x y e2 = y
  simp [cols, e2]

def mate (x : V) : V := if x.1 = 0 then (-x.2⁻¹,0) else (0,x.1⁻¹)

theorem mate_det {x : V} (h : x ≠ 0) : ω x (mate x) = 1 := by
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun hh => h (Prod.ext h1 hh)
    simp [ω, mate, h1, h2]
  · simp [ω, mate, h1]

theorem b_ext {a b : B} (h1 : a.val e1 = b.val e1)
    (h2 : a.val e2 = b.val e2) : a = b := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro v
  have hv : v.1 • e1 + v.2 • e2 = v := by ext <;> simp [e1,e2]
  calc
    a.val v = a.val (v.1 • e1 + v.2 • e2) := congrArg a.val hv.symm
    _ = b.val (v.1 • e1 + v.2 • e2) := by
      rw [map_add, map_add, ZMod.map_smul, ZMod.map_smul, ZMod.map_smul,
        ZMod.map_smul, h1, h2]
    _ = b.val v := congrArg b.val hv

theorem det_b (b : B) : ω (b.val e1) (b.val e2) = 1 ∨ ω (b.val e1) (b.val e2) = -1 := by
  rcases b.property with h|h
  · left; simpa [ω, e1, e2] using h e1 e2
  · right; simpa [ω, e1, e2] using h e1 e2

def pivot (x : V) (h : x ≠ 0) : B := frame x (mate x) (Or.inl (mate_det h))

@[simp] theorem pivot_e1 (x : V) (h) : (pivot x h).val e1 = x := frame_e1 _ _ _

end Plane

open Plane

theorem B_trans {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ b : B, b.val x = y := by
  refine ⟨pivot y hy * (pivot x hx)⁻¹, ?_⟩
  change (pivot y hy).val ((pivot x hx).val.symm x) = y
  have he : (pivot x hx).val.symm x = e1 :=
    (pivot x hx).val.symm_apply_eq.mpr (pivot_e1 x hx).symm
  rw [he, pivot_e1]

namespace Plane

abbrev Sign := {d : F // d = 1 ∨ d = -1}
abbrev Param := {x : V // x ≠ 0} × F × Sign

def second (x : V) (a d : F) : V := a • x + d • mate x

theorem second_det {x : V} (hx : x ≠ 0) (a d : F) : ω x (second x a d) = d := by
  calc
    ω x (second x a d) = d * ω x (mate x) := by simp [ω, second]; ring
    _ = d := by rw [mate_det hx, mul_one]

theorem second_param {x : V} (hx : x ≠ 0) (a d : F) :
    ω (second x a d) (mate x) = a := by
  calc
    ω (second x a d) (mate x) = a * ω x (mate x) := by simp [ω, second]; ring
    _ = a := by rw [mate_det hx, mul_one]

theorem expansion (x y z : V) : ω y z • x + ω x y • z = ω x z • y := by
  apply Prod.ext <;> simp [ω] <;> ring

def assemble : Param → B
  | (⟨x,hx⟩,a,⟨d,hd⟩) => frame x (second x a d) (by rw [second_det hx]; exact hd)

def read (b : B) : Param :=
  ⟨⟨b.val e1, by
    intro h
    have hn := signed_ne (det_b b)
    apply hn
    rw [h]
    simp [ω]⟩, ω (b.val e2) (mate (b.val e1)), ⟨_,det_b b⟩⟩

def coord : B ≃ Param where
  toFun := read
  invFun := assemble
  left_inv b := by
    apply b_ext
    · simp [read, assemble]
    · simp only [read, assemble, frame_e2, second]
      rw [expansion, mate_det (x := b.val e1) (read b).1.property, one_smul]
  right_inv := by
    rintro ⟨⟨x,hx⟩,a,⟨d,hd⟩⟩
    simp [read, assemble, second_det hx, second_param hx]

end Plane

theorem B_finite : Finite B := Finite.of_equiv Param coord.symm

theorem B_card : Nat.card B = 672 := by
  have hsign : Nat.card Sign = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hnz : Nat.card {x : V // x ≠ 0} = 48 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [Nat.card_congr coord, Nat.card_prod, Nat.card_prod, hnz, hsign, Nat.card_zmod]

namespace Plane

/-- An additive map on the plane is fixed by its values on an arbitrary basis. -/
theorem b_ext_pair {a b : B} {x y : V} (h : ω x y ≠ 0)
    (hx : a.val x = b.val x) (hy : a.val y = b.val y) : a = b := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro v
  obtain ⟨u,rfl⟩ := (cols_bij h).2 v
  change a.val (u.1 • x + u.2 • y) = b.val (u.1 • x + u.2 • y)
  rw [map_add, map_add, ZMod.map_smul, ZMod.map_smul, ZMod.map_smul,
    ZMod.map_smul, hx, hy]

theorem scalar_case (b : B) (h : ∀ v, ω v (b.val v) = 0) :
    b = 1 ∨ b = negB := by
  have h1 : (b.val e1).2 = 0 := by simpa [ω, e1] using h e1
  have h2 : (b.val e2).1 = 0 := by simpa [ω, e2] using h e2
  have h12 : (b.val e2).2 = (b.val e1).1 := by
    have e := h (e1 + e2)
    rw [map_add] at e
    simpa [ω,e1,e2,show (b.val ((1,0) : V)).2 = 0 from h1,
      show (b.val ((0,1) : V)).1 = 0 from h2,sub_eq_zero] using e
  have hd := det_b b
  simp only [ω, h1, h2, h12, zero_mul, sub_zero] at hd
  have sq : ∀ t : F, (t*t = 1 ∨ t*t = -1) → (t = 1 ∨ t = -1) := by decide
  rcases sq _ hd with e|e
  · left
    apply b_ext
    · exact Prod.ext e h1
    · exact Prod.ext h2 (h12.trans e)
  · right
    apply b_ext
    · rw [negB_apply]
      exact Prod.ext e (h1.trans (neg_zero : -(0:F)=0).symm)
    · rw [negB_apply]
      exact Prod.ext (h2.trans (neg_zero : -(0:F)=0).symm) (h12.trans e)

def shear (x : V) (k : F) : B :=
  ⟨{ toFun := fun z => z + (k * ω x z) • x
     invFun := fun z => z - (k * ω x z) • x
     left_inv := by
       intro z
       have he : ω x (z + (k * ω x z) • x) = ω x z := by simp [ω]; ring
       dsimp only
       rw [he, add_sub_cancel_right]
     right_inv := by
       intro z
       have he : ω x (z - (k * ω x z) • x) = ω x z := by simp [ω]; ring
       dsimp only
       rw [he, sub_add_cancel]
     map_add' := by
       intro z w
       have he : ω x (z+w) = ω x z + ω x w := by simp [ω]; ring
       rw [he, mul_add, add_smul]
       abel }, by
    left
    intro u v
    change ω (u + (k * ω x u) • x) (v + (k * ω x v) • x) = ω u v
    simp [ω]
    ring⟩

theorem shear_apply (x : V) (k : F) (z : V) :
    (shear x k).val z = z + (k * ω x z) • x := rfl

theorem shear_fix (x : V) (k : F) : (shear x k).val x = x := by
  simp [shear_apply, ω, mul_comm x.1 x.2]

theorem b_mul (a b : B) (v : V) : (a*b).val v = a.val (b.val v) := rfl

theorem b_inv (a : B) (v : V) : (a⁻¹).val v = a.val.symm v := rfl

theorem b_id (v : V) : (1 : B).val v = v := rfl

theorem seven (x : V) : (7:ℕ) • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul F, show ((7:ℕ) : F) = 0 by decide, zero_smul]

theorem traceThree (h : B) {x y : V} (hxy : ω x y ≠ 0)
    (hx : h.val x = x - y) (hy : h.val y = y - (x - y)) : h ^ 4 = negB := by
  apply b_ext_pair hxy
  · calc
      (h^4).val x = -x + (7:ℕ) • ((2:ℕ) • x - (3:ℕ) • y) := by
        simp only [pow_succ, pow_zero, b_mul, b_id, map_sub, hx, hy]
        abel
      _ = negB.val x := by rw [seven, add_zero, negB_apply]
  · calc
      (h^4).val y = -y + (7:ℕ) • ((5:ℕ) • y - (3:ℕ) • x) := by
        simp only [pow_succ, pow_zero, b_mul, b_id, map_sub, hx, hy]
        abel
      _ = negB.val y := by rw [seven, add_zero, negB_apply]

theorem traceOne (h : B) {x y : V} (hxy : ω x y ≠ 0)
    (hx : h.val x = x + y) (hy : h.val y = y - (x + y)) : h ^ 3 = negB := by
  apply b_ext_pair hxy <;>
    simp only [pow_succ, pow_zero, b_mul, b_id, map_sub, map_add, hx, hy, negB_apply] <;>
    abel

end Plane

/-- A non-scalar produces a commutator of trace three or one in the basis
of the two vectors x and gx. A power gives the central involution. -/
theorem B_neg (L : Subgroup B) [normal : L.Normal] (ht : L ≠ ⊥) : negB ∈ L := by
  have hex : ∃ g : B, g ∈ L ∧ g ≠ 1 := by
    by_contra! h
    apply ht
    exact le_bot_iff.mp (show L ≤ ⊥ from fun g hg => Subgroup.mem_bot.mpr (h g hg))
  obtain ⟨g,hg,hg1⟩ := hex
  by_cases hgx : ∀ x : V, ω x (g.val x) = 0
  · have hgn := (scalar_case g hgx).resolve_left hg1
    rwa [← hgn]
  push Not at hgx
  obtain ⟨x,hxy⟩ := hgx
  let y := g.val x
  let k := (ω x y)⁻¹
  let t := shear x k
  let q := g * t * g⁻¹
  let h := q * t⁻¹
  have hm : h ∈ L := by
    have ht' := normal.conj_mem g⁻¹ (L.inv_mem hg) t
    change g * t * g⁻¹ * t⁻¹ ∈ L
    rw [mul_assoc g t, mul_assoc g]
    exact L.mul_mem hg ht'
  have ht1 : t.val x = x := shear_fix x k
  have ht2 : t.val y = y + x := by
    change (shear x (ω x y)⁻¹).val y = y + x
    rw [shear_apply, inv_mul_cancel₀ (show ω x y ≠ 0 from hxy), one_smul]
  have qt : q.val y = y := by
    change g.val (t.val (g.val.symm (g.val x))) = g.val x
    rw [g.val.symm_apply_apply, ht1]
  have hxq : h.val x = q.val x := by
    change q.val (t.val.symm x) = q.val x
    rw [t.val.symm_apply_eq.mpr ht1.symm]
  have hyq : h.val y = y - h.val x := by
    have hty : t.val.symm y = y - x :=
      t.val.symm_apply_eq.mpr (by rw [map_sub, ht2, ht1, add_sub_cancel_right])
    change q.val (t.val.symm y) = y - h.val x
    rw [hty, map_sub, qt, hxq]
  have hx : h.val x = x + ((ω x y)⁻¹ * ω x (g.val.symm x)) • y := by
    rw [hxq]
    change g.val ((shear x k).val (g.val.symm x)) = _
    rw [shear_apply, map_add, g.val.apply_symm_apply, ZMod.map_smul]
  have hrev : ω y x = -ω x y := by unfold ω; ring
  change ω x y ≠ 0 at hxy
  rcases g.property with hd | hd
  · have he := hd x (g.val.symm x)
    rw [g.val.apply_symm_apply] at he
    change ω y x = _ at he
    rw [hrev] at he
    rw [← he, mul_neg, inv_mul_cancel₀ hxy, neg_one_smul, ← sub_eq_add_neg] at hx
    rw [hx] at hyq
    rw [← traceThree h hxy hx hyq]
    exact L.pow_mem hm _
  · have he := hd x (g.val.symm x)
    rw [g.val.apply_symm_apply] at he
    change ω y x = _ at he
    rw [hrev, neg_inj] at he
    rw [← he, inv_mul_cancel₀ hxy, one_smul] at hx
    rw [hx] at hyq
    rw [← traceOne h hxy hx hyq]
    exact L.pow_mem hm _

end K629
