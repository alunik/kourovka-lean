import K228.WordBase

namespace K228
universe u

/-- Quotient a monoid by the symmetric part of a translation-invariant total
preorder. A left inverse up to equivalence suffices to obtain a group. -/
private theorem groupOfRelation {M : Type u} [Monoid M] (r : M → M → Prop)
    (hrefl : ∀ x, r x x)
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (htotal : ∀ a b, r a b ∨ r b a)
    (hl : ∀ x a b, r a b → r (x*a) (x*b))
    (hr : ∀ x a b, r a b → r (a*x) (b*x))
    (j : M → M) (hj : ∀ x, r (j x * x) 1 ∧ r 1 (j x * x)) :
    ∃ (H : Type u) (_ : Group H) (_ : LinearOrder H) (_ : MulLeftMono H)
      (_ : MulRightMono H) (p : M →* H), (∀ w, p (j w) = (p w)⁻¹) ∧
        (∀ x y, p x ≤ p y ↔ r x y) := by
  classical
  let R : Setoid M :=
    ⟨fun a b => r a b ∧ r b a, fun a => ⟨hrefl a, hrefl a⟩, fun h => ⟨h.2, h.1⟩,
      fun h k => ⟨htrans _ _ _ h.1 k.1, htrans _ _ _ k.2 h.2⟩⟩
  let H := Quotient R
  let p := Quotient.mk R
  have sur : Function.Surjective p := Quotient.mk_surjective
  have eq (x y : M) : p x = p y ↔ r x y ∧ r y x := Quotient.eq
  let _ : One H := ⟨p 1⟩
  let _ : Mul H := ⟨Quotient.map₂ (· * ·) (by
    intro a b h c d k
    exact ⟨htrans _ _ _ (hr c a b h.1) (hl b c d k.1),
      htrans _ _ _ (hr d b a h.2) (hl a d c k.2)⟩)⟩
  have pm (x y : M) : p x * p y = p (x*y) := rfl
  have po : (1 : H) = p 1 := rfl
  have canc (x : M) : p (j x) * p x = (1 : H) := (eq _ _).mpr (hj x)
  let _ : Group H := {
    mul_assoc := by
      intro a b c
      obtain ⟨x,rfl⟩ := sur a
      obtain ⟨y,rfl⟩ := sur b
      obtain ⟨z,rfl⟩ := sur c
      rw [pm, pm, pm, pm, mul_assoc]
    one_mul := by
      intro a
      obtain ⟨x,rfl⟩ := sur a
      rw [po, pm, one_mul]
    mul_one := by
      intro a
      obtain ⟨x,rfl⟩ := sur a
      rw [po, pm, mul_one]
    inv := fun h => p (j (Quotient.out h))
    inv_mul_cancel := by
      intro a
      have he : p (Quotient.out a) = a := Quotient.out_eq a
      exact (congrArg (p (j (Quotient.out a)) * ·) he.symm).trans (canc _)
  }
  let _ : LE H := ⟨Quotient.lift₂ r (by
    intro a b c d h k
    apply propext
    exact ⟨fun t => htrans _ _ _ (htrans _ _ _ h.2 t) k.1,
           fun t => htrans _ _ _ (htrans _ _ _ h.1 t) k.2⟩)⟩
  have pe (x y : M) : p x ≤ p y ↔ r x y := Iff.rfl
  let _ : LinearOrder H := {
    le_refl := by
      intro a
      obtain ⟨x,rfl⟩ := sur a
      exact hrefl x
    le_trans := by
      intro a b c
      obtain ⟨x,rfl⟩ := sur a
      obtain ⟨y,rfl⟩ := sur b
      obtain ⟨z,rfl⟩ := sur c
      exact htrans x y z
    le_antisymm := by
      intro a b
      obtain ⟨x,rfl⟩ := sur a
      obtain ⟨y,rfl⟩ := sur b
      exact fun h k => (eq x y).mpr ⟨h,k⟩
    le_total := by
      intro a b
      obtain ⟨x,rfl⟩ := sur a
      obtain ⟨y,rfl⟩ := sur b
      exact htotal x y
    toDecidableLE := Classical.decRel _
  }
  have ml : MulLeftMono H := by
    constructor
    intro a b c
    obtain ⟨x,rfl⟩ := sur a
    obtain ⟨y,rfl⟩ := sur b
    obtain ⟨z,rfl⟩ := sur c
    exact hl x y z
  have mr : MulRightMono H := by
    constructor
    intro a b c
    obtain ⟨x,rfl⟩ := sur a
    obtain ⟨y,rfl⟩ := sur b
    obtain ⟨z,rfl⟩ := sur c
    exact hr x y z
  exact ⟨H, inferInstance, inferInstance, ml, mr,
    MonoidHom.mk' p (fun x y => (pm x y).symm),
    fun x => eq_inv_of_mul_eq_one_left (canc x), pe⟩

/-- Use only the zero and positive tests on the sign function. Its nonzero
values need not have absolute value one. -/
theorem orderedQuot {G : Type u} [Group G] [LinearOrder G] {C : Sys G}
    (s : Word C → ℤ) (hc : ∀ u w, s (u*w) = s (w*u)) (hi : ∀ w, s (star w) = -s w)
    (hz : ∀ w, s (star w * w) = 0)
    (hm : ∀ u w, 0 ≤ s u → 0 ≤ s w → 0 ≤ s (u*w) ∧ (s (u*w) = 0 ↔ s u = 0 ∧ s w = 0)) :
    ∃ (H : Type u) (_ : Group H) (_ : LinearOrder H) (_ : MulLeftMono H)
      (_ : MulRightMono H) (p : Word C →* H), (∀ w, p (star w) = (p w)⁻¹) ∧
        (∀ w, p w = 1 ↔ s w = 0) ∧ (∀ w, 1 < p w ↔ 0 < s w) := by
  have drop (z w : Word C) (h : s z = 0) : 0 ≤ s (z*w) ↔ 0 ≤ s w := by
    refine ⟨fun hp => ?_, fun h' => (hm z w h.ge h').1⟩
    by_contra! hn
    have hv : 0 < s (star w) := by rw [hi]; omega
    have hu : 0 = s (star z) := by rw [hi, h, neg_zero]
    obtain ⟨h₁, h₂⟩ := hm _ _ hv.le hu.le
    have h₃ : s (star w * star z) ≠ 0 := fun he => hv.ne' ((h₂.mp he).1)
    rw [← star_mul, hi] at h₁ h₃
    omega
  have middle (a z b : Word C) (h : s z = 0) : 0 ≤ s (a*z*b) ↔ 0 ≤ s (a*b) := by
    rw [mul_assoc, hc a _, mul_assoc, drop z _ h, hc b a]
  let r := fun x y => 0 ≤ s (star x * y)
  have hrefl (a : Word C) : r a a := (hz a).ge
  have htrans (a b c : Word C) (hab : r a b) (hbc : r b c) : r a c := by
    have h := (hm _ _ hab hbc).1
    rw [← mul_assoc, mul_assoc (star a) b (star b)] at h
    exact (middle _ _ _ ((hc b _).trans (hz b))).mp h
  have htotal (a b : Word C) : r a b ∨ r b a := by
    have h := hi (star a * b)
    rw [star_mul, star_star] at h
    unfold r
    omega
  have hl (x a b : Word C) (h : r a b) : r (x*a) (x*b) := by
    unfold r
    rw [star_mul, ← mul_assoc, mul_assoc (star a) (star x) x]
    exact (middle _ _ _ (hz x)).mpr h
  have hr (x a b : Word C) (h : r a b) : r (a*x) (b*x) := by
    unfold r
    rw [star_mul, mul_assoc, hc (star x) _, ← mul_assoc (star a) b x,
      mul_assoc (star a * b) x (star x), hc _ (x * star x)]
    exact (drop _ _ ((hc x _).trans (hz x))).mpr h
  have hj (w : Word C) : r (star w * w) 1 ∧ r 1 (star w * w) := by
    simp [r, star_mul, hz]
  obtain ⟨H, ig, io, il, ir, p, hinv, hle⟩ :=
    groupOfRelation r hrefl htrans htotal hl hr star hj
  have hlo (w : Word C) : 1 ≤ p w ↔ 0 ≤ s w := by simpa [r] using hle 1 w
  have hhi (w : Word C) : p w ≤ 1 ↔ 0 ≤ -s w := by simpa [r, hi] using hle w 1
  refine ⟨H, ig, io, il, ir, p, hinv, ?_, ?_⟩
  · intro w
    rw [le_antisymm_iff, hhi, hlo]
    omega
  · intro w
    rw [lt_iff_le_not_ge, hlo, hhi]
    omega

end K228
