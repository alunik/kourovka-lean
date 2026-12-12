import K937.Limit

/-! A coordinatewise action preserving valuations descends to the limit field. -/

namespace K937.Ultra
open Filter
noncomputable section

variable (D : ℕ → DV) {P : Type} [Group P]
  (ρ : ∀ n, P →* ((D n).K ≃+* (D n).K))
  (hv : ∀ n p x, (D n).v (ρ n p x) = (D n).v x)

include hv in
private theorem move_ge (n : ℕ) (p : P) {x : (D n).K} {i : ℤ}
    (h : (D n).Ge x i) : (D n).Ge (ρ n p x) i := by
  rcases h with rfl | h
  · exact Or.inl (map_zero _)
  · exact Or.inr (by rw [hv]; exact h)

/-- Action on bounded representatives. -/
def coordBd (p : P) : bd D →+* bd D where
  toFun x := ⟨fun n => ρ n p (x.val n), by
    obtain ⟨i, hi⟩ := x.property
    exact ⟨i, hi.mono fun n hn => move_ge D ρ hv n p hn⟩⟩
  map_one' := Subtype.ext (funext fun n => map_one (ρ n p))
  map_zero' := Subtype.ext (funext fun n => map_zero (ρ n p))
  map_add' x y := Subtype.ext (funext fun n => map_add (ρ n p) (x.val n) (y.val n))
  map_mul' x y := Subtype.ext (funext fun n => map_mul (ρ n p) (x.val n) (y.val n))

private def descend (p : P) : Q D →+* Q D :=
  Ideal.Quotient.lift (small D) ((mk D).comp (coordBd D ρ hv p)) (by
    intro x hx
    apply (zero_iff D (coordBd D ρ hv p x)).mpr
    intro i
    exact (hx i).mono fun n hn => move_ge D ρ hv n p hn)

private theorem descend_one : descend D ρ hv 1 = RingHom.id (Q D) := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change mk D (coordBd D ρ hv 1 a) = mk D a
  apply congrArg (mk D)
  refine Subtype.ext (funext fun n => ?_)
  change ρ n 1 (a.val n) = a.val n
  rw [map_one, RingAut.one_apply]

private theorem descend_mul (p q : P) :
    (descend D ρ hv p).comp (descend D ρ hv q) = descend D ρ hv (p*q) := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change mk D (coordBd D ρ hv p (coordBd D ρ hv q a)) = mk D (coordBd D ρ hv (p*q) a)
  apply congrArg (mk D)
  refine Subtype.ext (funext fun n => ?_)
  change ρ n p (ρ n q (a.val n)) = ρ n (p*q) (a.val n)
  rw [map_mul, RingAut.mul_apply]

/-- The induced group homomorphism into the automorphisms of the limit field. -/
def coord : P →* ((limit D).K ≃+* (limit D).K) where
  toFun p := RingEquiv.ofRingHom (R := Q D) (S := Q D)
    (descend D ρ hv p) (descend D ρ hv p⁻¹)
    (by rw [descend_mul, mul_inv_cancel, descend_one])
    (by rw [descend_mul, inv_mul_cancel, descend_one])
  map_one' := RingEquiv.ext fun x => DFunLike.congr_fun (descend_one D ρ hv) x
  map_mul' p q := RingEquiv.ext fun x => DFunLike.congr_fun (descend_mul D ρ hv p q).symm x

theorem coord_mk (p : P) (x : bd D) :
    coord D ρ hv p (mk D x) = mk D (coordBd D ρ hv p x) := rfl

theorem coord_iso (p : P) (x : (limit D).K) :
    (limit D).v (coord D ρ hv p x) = (limit D).v x := by
  by_cases hz : x = 0
  · rw [hz, map_zero]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := small D) x
  refine (ord_unique D (coordBd D ρ hv p a) (i := ord D (mk D a)) ?_).2
  filter_upwards [ord_spec D a hz] with n hn
  exact ⟨(map_ne_zero (ρ n p)).mpr hn.1, (hv n p _).trans hn.2⟩

theorem coord_diff (p : P) (x : bd D) (i : ℤ) :
    (limit D).Ge (coord D ρ hv p (mk D x) - (show (limit D).K from mk D x)) i ↔
      ∀ᶠ n in U, (D n).Ge (ρ n p (x.val n) - x.val n) i := by
  change (limit D).Ge (mk D (coordBd D ρ hv p x) - mk D x) i ↔ _
  rw [← map_sub]
  exact limit_ge D (coordBd D ρ hv p x - x) i

end
end K937.Ultra
