import K62.Defs

/-! Isomorphisms of the parametrized groups of 6.2. The product on each
coordinate set is used only as a binary operation. -/
set_option autoImplicit false
namespace K62
universe u

namespace IsoProof
variable {G Q A R B : Type u} [Group G] [Group Q] [CommGroup A] [Group R] [CommGroup B]
  {N : Q → Set Q} {M : R → Set R} {f : Q → Q → A} {k : R → R → B}

private def op (f : Q → Q → A) (p q : A × Q) : A × Q :=
  (p.1 * q.1 * f p.2 q.2, p.2 * q.2)

private theorem inv_op (e : G ≃ A × Q)
    (he : ∀ g h, e (g*h) = op f (e g) (e h)) (p q : A × Q) :
    e.symm (op f p q) = e.symm p * e.symm q := by
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply]

/-- The isolated vertex condition identifies the center intrinsically. -/
private theorem central (hf : Fits N f) (p : A × Q) :
    p.2 = 1 ↔ ∀ q, op f p q = op f q p := by
  rcases p with ⟨a, x⟩
  change x = 1 ↔ _
  constructor
  · rintro rfl ⟨b, y⟩
    simp [op, hf.1.1, hf.1.2.1, mul_comm a b]
  · intro h
    apply (hf.2.1 x).mp
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have w := h (1, y)
    have hw : a * f x y = a * f y x := by
      simpa [op] using congrArg Prod.fst w
    exact ((hf.2.2 x y).mp hy) ⟨congrArg Prod.snd w, mul_left_cancel hw⟩

private theorem extract (hf : Fits N f) (hk : Fits M k)
    (e : A × Q ≃ B × R) (he : ∀ p q, e (op f p q) = op k (e p) (e q)) :
    Equivalent f k := by
  have centers (p : A × Q) : (e p).2 = 1 ↔ p.2 = 1 := by
    rw [central hk, central hf]
    constructor
    · intro h q
      apply e.injective
      rw [he, he, h (e q)]
    · intro h q
      obtain ⟨t, rfl⟩ := e.surjective q
      rw [← he, ← he, h t]
  let c : A → B := fun a => (e (a, 1)).1
  let v : Q → R := fun x => (e (1, x)).2
  let b : Q → B := fun x => (e (1, x)).1
  have ec (a : A) : e (a, 1) = (c a, 1) := Prod.ext rfl ((centers (a, 1)).mpr rfl)
  have es (x : Q) : e (1, x) = (b x, v x) := rfl
  have split (a : A) (x : Q) : e (a, x) = (c a * b x, v x) := by
    have h := he (a, 1) (1, x)
    rw [ec a, es x] at h
    simpa [op, hf.1.1, hk.1.1] using h
  have cb : Function.Bijective c := by
    constructor
    · intro a d h
      have ha : e (a, 1) = e (d, 1) := by rw [ec, ec, h]
      exact congrArg Prod.fst (e.injective ha)
    · intro d
      obtain ⟨⟨a, x⟩, h⟩ := e.surjective (d, 1)
      have hx : x = 1 := (centers (a, x)).mp (congrArg Prod.snd h)
      subst x
      exact ⟨a, congrArg Prod.fst h⟩
  have cm (a d : A) : c (a * d) = c a * c d := by
    have h := he (a, 1) (d, 1)
    rw [ec a, ec d] at h
    simpa [op, hf.1.1, hk.1.1, c] using congrArg Prod.fst h
  have vb : Function.Bijective v := by
    constructor
    · intro x y h
      obtain ⟨a, ha⟩ := cb.2 (b y * (b x)⁻¹)
      have hxy : e (a, x) = e (1, y) := by
        rw [split a x, es y, ha, h, inv_mul_cancel_right]
      exact congrArg Prod.snd (e.injective hxy)
    · intro y
      obtain ⟨⟨a, x⟩, h⟩ := e.surjective (1, y)
      rw [split] at h
      exact ⟨x, congrArg Prod.snd h⟩
  have rel (x y : Q) :
      (c (f x y) * b (x*y), v (x*y)) = (b x * b y * k (v x) (v y), v x * v y) := by
    have h := he (1, x) (1, y)
    have hxy : op f (1, x) (1, y) = (f x y, x*y) := by simp [op]
    rw [hxy, split, es x, es y] at h
    exact h
  let α : A ≃* B := { Equiv.ofBijective c cb with map_mul' := cm }
  let ν : Q ≃* R := { Equiv.ofBijective v vb with
    map_mul' := fun x y => congrArg Prod.snd (rel x y) }
  exact ⟨α, ν, b, fun x y => congrArg Prod.fst (rel x y)⟩

private theorem build (h : Equivalent f k) :
    ∃ e : A × Q ≃ B × R, ∀ p q, e (op f p q) = op k (e p) (e q) := by
  obtain ⟨a, v, b, hb⟩ := h
  let e : A × Q ≃ B × R :=
    { toFun := fun p => (a p.1 * b p.2, v p.2)
      invFun := fun p => (a.symm (p.1 * (b (v.symm p.2))⁻¹), v.symm p.2)
      left_inv := by rintro ⟨c, x⟩; simp
      right_inv := by rintro ⟨d, y⟩; simp }
  refine ⟨e, ?_⟩
  rintro ⟨c, x⟩ ⟨d, y⟩
  change (a (c*d*f x y) * b (x*y), v (x*y)) =
    (a c * b x * (a d * b y) * k (v x) (v y), v x * v y)
  rw [map_mul a, map_mul a, map_mul v, mul_assoc _ (a (f x y)), hb]
  exact Prod.ext (by dsimp; ac_rfl) rfl

end IsoProof

open IsoProof in
theorem iso_iff {G T Q A R B : Type u} [Group G] [Group T] [Group Q] [CommGroup A]
    [Group R] [CommGroup B] {N : Q → Set Q} {M : R → Set R} {f : Q → Q → A}
    {k : R → R → B} (hf : Fits N f) (hk : Fits M k) (hg : Model G f) (ht : Model T k) :
    Nonempty (G ≃* T) ↔ Equivalent f k := by
  obtain ⟨g, hg⟩ := hg
  obtain ⟨t, ht⟩ := ht
  change ∀ x y, g (x*y) = op f (g x) (g y) at hg
  change ∀ x y, t (x*y) = op k (t x) (t y) at ht
  constructor
  · rintro ⟨u⟩
    refine extract hf hk ((g.symm.trans u.toEquiv).trans t) ?_
    intro p q
    change t (u (g.symm (op f p q))) = op k (t (u (g.symm p))) (t (u (g.symm q)))
    rw [inv_op g hg, map_mul, ht]
  · intro h
    obtain ⟨e, he⟩ := build h
    refine ⟨{ (g.trans e).trans t.symm with map_mul' := ?_ }⟩
    intro x y
    change t.symm (e (g (x*y))) = t.symm (e (g x)) * t.symm (e (g y))
    rw [hg, he, inv_op t ht]

end K62
