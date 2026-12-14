import K814.Aff
import K814.SumPoly

/-! # Composition, conjugation and inversion of triangular polynomial maps -/

namespace K814

variable {f g : Vec → Vec} {n : ℕ}

/-- Each coordinate of a triangular affine map is polynomial in the full
family of coordinates. -/
theorem Aff.pol (h : Aff f n) (i : ℕ) :
    Pol (fun (j : ℕ) (x : Vec) => x j) (fun x => f x i) := by
  obtain ⟨a, _, hp⟩ := h.1 i
  let w (j : ℕ) (x : Vec) := x j
  have H := hp.subst (w := w) id (fun j => Pol.var (v := w) j.val)
  simpa only [id_eq, w, sub_add_cancel] using H.add ((Pol.const a).mul (Pol.var (v := w) i))

theorem Aff.ext (hf : Aff f n) (hg : Aff g n) (he : ∀ x : IVec, f (up x) = g (up x)) :
    f = g := by
  funext x i
  have h := pol_ext (hf.pol i) (hg.pol i) (fun z => congrFun (he z) i)
  exact congrFun h x

theorem Tri.ext (hf : Tri f n) (hg : Tri g n) (he : ∀ x : IVec, f (up x) = g (up x)) :
    f = g :=
  hf.aff.ext hg.aff he

private theorem highCoordinate (h : Aff f n) {i j : ℕ} (hij : i < j) :
    Pol (coords i) (fun x => f x j) := by
  obtain ⟨a, _, hp⟩ := h.1 j
  have H := hp.subst (w := coords i) id
    (fun k => Pol.var (v := coords i) ⟨k.val, lt_trans hij k.property⟩)
  have hx : Pol (coords i) (fun x => x j) := Pol.var (v := coords i) ⟨j, hij⟩
  simpa only [id_eq, sub_add_cancel] using H.add ((Pol.const a).mul hx)

private theorem pullHigh (h : Aff f n) {i : ℕ} {p : Vec → ℚ} (hp : Pol (coords i) p) :
    Pol (coords i) (fun x => p (f x)) :=
  hp.subst f (fun j => highCoordinate h j.property)

/-- Under composition, the new increment is the sum of one pulled-back
increment and the increment of the inner map. -/
theorem Tri.comp (hf : Tri f n) (hg : Tri g n) : Tri (f ∘ g) n := by
  constructor
  · intro i
    convert (pullHigh hg.aff (hf.1 i)).add (hg.1 i) using 1
    funext x
    simp only [Function.comp_apply]
    ring
  · intro i hi x
    exact (hf.2 i hi (g x)).trans (hg.2 i hi x)

/-- The diagonal terms cancel when an affine triangular coordinate change
conjugates a triangular translation. -/
theorem conjugate_tri {e p : Equiv.Perm Vec} (h : Aff e n) (hi : Aff (⇑e⁻¹) n)
    (ht : Tri p n) : Tri (⇑(e⁻¹ * p * e)) n := by
  constructor
  · intro i
    obtain ⟨a, _, hp⟩ := hi.1 i
    have incr : Pol (coords i) (fun x => e⁻¹ (p x) i - e⁻¹ x i) := by
      convert ((pullHigh ht.aff hp).sub hp).add ((Pol.const a).mul (ht.1 i)) using 1
      funext x
      ring
    have inv (x : Vec) : e⁻¹ (e x) = x := e.symm_apply_apply x
    simpa only [Equiv.Perm.mul_apply, inv] using pullHigh h incr
  · intro i hni x
    exact (hi.2 i hni (p (e x))).trans ((ht.2 i hni (e x)).trans (h.2 i hni x))

/-- After k correction steps all coordinates i with n < i + k are solved.
At the next coordinate, the higher entries are already correct. -/
private theorem solveTop (h : Aff f n) (k : ℕ) :
    ∃ g : Vec → Vec, Aff g n ∧ ∀ i, n < i + k → ∀ x, f (g x) i = x i := by
  induction k with
  | zero =>
    have hid : Tri id n := by
      refine ⟨fun i => ?_, fun _ _ _ => rfl⟩
      simpa only [id_eq, sub_self] using Pol.const (v := coords i) 0
    exact ⟨id, hid.aff, h.2⟩
  | succ k ih =>
    obtain ⟨g, hg, solved⟩ := ih
    choose a ha hp using h.1
    let u : Vec → Vec := fun x i => g x i + (a i)⁻¹ * (x i - f (g x) i)
    have unchanged (j : ℕ) (hj : n < j + k) (x : Vec) : u x j = g x j := by
      simp [u, solved j hj x]
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine ⟨(a i)⁻¹, inv_ne_zero (ha i), ?_⟩
      convert (Pol.const (-(a i)⁻¹)).mul (pullHigh hg (hp i)) using 1
      funext x
      dsimp only [u]
      field_simp [ha i]
      ring
    · intro i hi x
      exact (unchanged i (by omega) x).trans (hg.2 i hi x)
    · intro i hi x
      have eqn : f (u x) i - a i * u x i = f (g x) i - a i * g x i :=
        (hp i).agree (x := u x) (y := g x)
          (fun j => unchanged j.val (by have := j.property; omega) x)
      have hc : a i * u x i = a i * g x i + (x i - f (g x) i) := by
        dsimp only [u]
        rw [mul_add, mul_inv_cancel_left₀ (ha i)]
      linarith only [eqn, hc]

private theorem affineRightInverse (h : Aff f n) :
    ∃ g : Vec → Vec, Aff g n ∧ ∀ x, f (g x) = x := by
  obtain ⟨g, hg, hs⟩ := solveTop h (n + 1)
  exact ⟨g, hg, fun x => funext fun i => hs i (by omega) x⟩

/-- Solving down through coordinate zero yields a triangular right inverse.
Applying the same construction to it makes the inverse two-sided. -/
theorem Aff.perm (h : Aff f n) :
    ∃ e : Equiv.Perm Vec, (∀ x, e x = f x) ∧ Aff (⇑e⁻¹) n := by
  obtain ⟨g, hg, fg⟩ := affineRightInverse h
  obtain ⟨k, _, gk⟩ := affineRightInverse hg
  have gf (x : Vec) : g (f x) = x := by
    rw [← gk x, fg]
  let e : Equiv.Perm Vec := { toFun := f, invFun := g, left_inv := gf, right_inv := fg }
  exact ⟨e, fun _ => rfl, hg⟩

end K814
