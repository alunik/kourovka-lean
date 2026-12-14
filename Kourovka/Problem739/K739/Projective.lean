import K739.Defs

/-!
The projective action of the two generators. We keep the four entries of a
determinant-one matrix as witnesses throughout the proof, without identifying
the abstract image with any other model of the projective group.
-/

noncomputable section
open Equiv
namespace K739

theorem A_pow_eq_shift (p : ℕ) [Fact p.Prime] (n : ℕ) :
    A p ^ n = shift (n : ZMod p) := by
  induction n with
  | zero =>
    ext x
    cases x <;> simp [shift]
  | succ n ih =>
    rw [pow_succ', ih]
    ext x
    cases x <;> simp [A, shift, add_assoc]

theorem projective_A_order (p : ℕ) [Fact p.Prime] : A p ^ p = 1 := by
  rw [A_pow_eq_shift, ZMod.natCast_self]
  ext x
  cases x <;> simp [shift]

theorem projective_B_sq (p : ℕ) [Fact p.Prime] : B p ^ 2 = 1 := by
  rw [pow_two]
  apply Equiv.ext
  intro x
  exact negRecip_inv x

variable {p : ℕ} [Fact p.Prime]

private def rep (u v : ZMod p) : Pt p :=
  if v = 0 then none else some (u / v)

private structure Realizes (g : Perm (Pt p)) (a b c d : ZMod p) : Prop where
  det : a * d - b * c = 1
  action : ∀ u v : ZMod p, u ≠ 0 ∨ v ≠ 0 →
    g (rep u v) = rep (a * u + b * v) (c * u + d * v)

private theorem nonsingular {a b c d u v : ZMod p} (h : a * d - b * c = 1)
    (huv : u ≠ 0 ∨ v ≠ 0) : a * u + b * v ≠ 0 ∨ c * u + d * v ≠ 0 := by
  by_contra! hf
  rcases huv with hu | hv
  · apply hu
    linear_combination d * hf.1 - b * hf.2 - u * h
  · apply hv
    linear_combination a * hf.2 - c * hf.1 - v * h

private theorem Realizes.mul {g f : Perm (Pt p)} {a b c d i j k l : ZMod p}
    (h : Realizes g a b c d) (t : Realizes f i j k l) :
    Realizes (g * f) (a * i + b * k) (a * j + b * l)
      (c * i + d * k) (c * j + d * l) := by
  constructor
  · linear_combination (i * l - j * k) * h.det + t.det
  · intro u v huv
    rw [Perm.mul_apply, t.action u v huv, h.action _ _ (nonsingular t.det huv)]
    congr 1 <;> ring

private theorem Realizes.inv {g : Perm (Pt p)} {a b c d : ZMod p}
    (h : Realizes g a b c d) : Realizes (g⁻¹) d (-b) (-c) a := by
  have det : d * a - -b * -c = 1 := by linear_combination h.det
  refine ⟨det, ?_⟩
  intro u v huv
  rw [Perm.inv_eq_iff_eq, h.action _ _ (nonsingular det huv)]
  congr 1
  · linear_combination -u * h.det
  · linear_combination -v * h.det

private theorem Realizes.scalar {g : Perm (Pt p)} (h : Realizes g (-1) 0 0 (-1)) :
    g = 1 := by
  apply Equiv.ext
  intro x
  cases x with
  | none => simpa [rep] using h.action 1 0 (Or.inl one_ne_zero)
  | some x => simpa [rep] using h.action x 1 (Or.inr one_ne_zero)

private theorem realizes_shift (i : ZMod p) : Realizes (shift i) 1 i 0 1 := by
  constructor
  · simp
  · intro u v _
    by_cases hv : v = 0
    · simp [rep, hv, shift]
    · simp [rep, hv, shift, add_div]

private theorem realizes_B (p : ℕ) [Fact p.Prime] : Realizes (B p) 0 (-1) 1 0 := by
  constructor
  · simp
  · intro u v huv
    change negRecip (rep u v) = _
    by_cases hv : v = 0
    · have hu := huv.resolve_right (not_not.mpr hv)
      simp [negRecip, rep, hv, hu]
    by_cases hu : u = 0
    · simp [negRecip, rep, hv, hu]
    · simp [negRecip, rep, hv, hu, div_ne_zero hu hv, inv_div, neg_div]

private theorem realizes_shift_B (i : ZMod p) :
    Realizes (shift i * B p) i (-1) 1 0 := by
  simpa using (realizes_shift i).mul (realizes_B p)

theorem projective_AB_cube (p : ℕ) [Fact p.Prime] : (A p * B p) ^ 3 = 1 := by
  have h : Realizes (A p * B p) 1 (-1) 1 0 := realizes_shift_B 1
  rw [pow_succ, pow_two]
  apply Realizes.scalar
  simpa using (h.mul h).mul h

theorem projective_W_sq (s : ZMod p) (hs : s ≠ 0) :
    (A p ^ s.val * B p * A p ^ (2 / s).val * B p) ^ 2 = 1 := by
  rw [A_pow_eq_shift, A_pow_eq_shift, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    mul_assoc (shift s * B p), pow_two]
  have hst : s * (2 / s) = 2 := by field_simp
  have h : Realizes (shift s * B p * (shift (2 / s) * B p)) 1 (-s) (2 / s) (-1) := by
    convert (realizes_shift_B s).mul (realizes_shift_B (2 / s)) using 1 <;> simp [hst]
    ring
  apply Realizes.scalar
  have hts : 2 / s * s = 2 := by rw [mul_comm, hst]
  convert h.mul h using 1 <;> simp [hst, hts] <;> ring

private def gen (p : ℕ) [Fact p.Prime] : Bool → Perm (Pt p)
  | false => A p
  | true => B p

private theorem projective_rels (s : ZMod p) (hs : s ≠ 0) :
    ∀ r ∈ rels p s.val (2 / s).val, FreeGroup.lift (gen p) r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simpa [gen] using projective_A_order p
  · simpa [gen] using projective_B_sq p
  · simpa [gen] using projective_AB_cube p
  · simpa [gen] using projective_W_sq s hs

/-- The homomorphism to the permutation group of the projective line. -/
def quotientMap (s : ZMod p) (hs : s ≠ 0) :
    Pres p s.val (2 / s).val →* Perm (Pt p) :=
  PresentedGroup.toGroup (projective_rels s hs)

@[simp] theorem quotientMap_a (s : ZMod p) (hs : s ≠ 0) :
    quotientMap s hs (PresentedGroup.of false) = A p := by
  exact PresentedGroup.toGroup.of (projective_rels s hs)

@[simp] theorem quotientMap_b (s : ZMod p) (hs : s ≠ 0) :
    quotientMap s hs (PresentedGroup.of true) = B p := by
  exact PresentedGroup.toGroup.of (projective_rels s hs)

private theorem realizes_map (s : ZMod p) (hs : s ≠ 0)
    (x : Pres p s.val (2 / s).val) :
    ∃ a b c d, Realizes (quotientMap s hs x) a b c d := by
  induction x using PresentedGroup.induction_on with
  | H w =>
    induction w with
    | one =>
      rw [map_one, map_one]
      exact ⟨1, 0, 0, 1, by simp, by intro u v _; simp⟩
    | of j =>
      change ∃ a b c d, Realizes (quotientMap s hs (PresentedGroup.of j)) a b c d
      cases j
      · rw [quotientMap_a]
        exact ⟨_, _, _, _, realizes_shift 1⟩
      · rw [quotientMap_b]
        exact ⟨_, _, _, _, realizes_B p⟩
    | inv_of j ih =>
      obtain ⟨a, b, c, d, h⟩ := ih
      rw [map_inv, map_inv]
      exact ⟨_, _, _, _, h.inv⟩
    | mul x y hx hy =>
      obtain ⟨_, _, _, _, h⟩ := hx
      obtain ⟨_, _, _, _, t⟩ := hy
      rw [map_mul, map_mul]
      exact ⟨_, _, _, _, h.mul t⟩

/-- A permutation in the image that fixes infinity is affine on the finite chart. -/
theorem affine_of_fix (s : ZMod p) (hs : s ≠ 0) (g : (quotientMap s hs).range)
    (h : g.val none = none) :
    ∃ d e : ZMod p, ∀ x : ZMod p, g.val (some x) = some (d * x + e) := by
  obtain ⟨w, hw⟩ := g.property
  obtain ⟨a, b, c, d, t⟩ := realizes_map s hs w
  rw [hw] at t
  have hc : c = 0 := by
    by_contra hc
    have hf := t.action 1 0 (Or.inl one_ne_zero)
    simp [rep, h, hc] at hf
  subst c
  have hd : d ≠ 0 := by
    intro he
    have := t.det
    simp [he] at this
  refine ⟨a / d, b / d, fun x => ?_⟩
  simpa [rep, hd, add_div, div_mul_eq_mul_div] using t.action x 1 (Or.inr one_ne_zero)

end K739
