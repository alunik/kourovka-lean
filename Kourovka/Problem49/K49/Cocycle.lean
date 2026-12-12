import K49.Representation
import K49.CocycleGen

/-!
## Rational crossed homomorphisms for the integral plane and its optional sign factor

The finite relations among the three generators determine a conjugating vector.
Writing `r,t,j` for the cocycle values on the generators in the order used below,
its coordinates are `(j₁/2, r₂/2, t₄+r₂, t₂-r₂)`. The row reduction in
`K49.CocycleGen` propagates the resulting equations to all of GL₂(ℤ).
The calculation takes place on the quotient, so the representatives chosen
in the ambient group need not define a group homomorphism.
-/
noncomputable section
namespace K49
namespace Cocycle

theorem rform (x : E) : rho rot false x = (x.1,-x.2.1,-x.2.2.2,-x.2.2.1) := by
  ext <;> norm_num [rho,det,D,p,q]

theorem tform (x : E) : rho turn false x =
    (x.1,-x.2.1-x.2.2.2,-x.2.2.2,x.2.2.2-x.2.2.1+2*x.2.1) := by
  ext <;> norm_num [rho,det,D,p,q]
  ring

theorem jform (x : E) : rho swap false x = (-x.1,x.2.1,-x.2.2.2,-x.2.2.1) := by
  ext <;> norm_num [rho,det,D,p,q]

theorem comp (A B : L) (x : E) :
    rho (A * B) false x = rho A false (rho B false x) :=
  rho_mul A B false false x

theorem compSign (A : L) (b : Bool) (x : E) :
    rho A b x = rho A false (rho 1 b x) := by
  simpa using rho_mul A 1 false b x

/-- The three torsion relations and the two reflection relations suffice. -/
theorem agree_generators (c : L → E) (c1 : c 1 = 0)
    (cm : ∀ A B, c (A*B) = c A + rho A false (c B)) :
    ∃ z : E, c rot = z - rho rot false z ∧
             c turn = z - rho turn false z ∧
             c swap = z - rho swap false z := by
  have hrr : rot*rot*(rot*rot) = 1 := by ext <;> simp
  have htt : turn*(turn*turn) = rot*rot := by ext <;> simp
  have hjj : swap*swap = 1 := by ext <;> simp
  have hrj : rot*(swap*(rot*swap)) = 1 := by ext <;> simp
  have htj : turn*(swap*(turn*swap)) = 1 := by ext <;> simp
  have rc : c (rot*rot) = 0 := by
    have h := congrArg c hrr
    rw [cm, comp, c1, rform, rform] at h
    simp [Prod.ext_iff] at h
    ext <;> simp <;> linarith
  have tc : c (turn*(turn*turn)) = 0 := by rw [htt,rc]
  have jc : c (swap*swap) = 0 := by rw [hjj,c1]
  have rj : c (rot*(swap*(rot*swap))) = 0 := by rw [hrj,c1]
  have tj : c (turn*(swap*(turn*swap))) = 0 := by rw [htj,c1]
  refine ⟨((c swap).1 / 2, (c rot).2.1 / 2,
    (c turn).2.2.2 + (c rot).2.1, (c turn).2.1 - (c rot).2.1), ?_, ?_, ?_⟩
  all_goals
    ext <;> simp [cm,rform,tform,jform,Prod.ext_iff] at rc tc jc rj tj ⊢ <;> linarith

theorem agree (c : L → E) (c1 : c 1 = 0)
    (cm : ∀ A B, c (A*B) = c A + rho A false (c B)) :
    ∃ z : E, ∀ A, c A = z - rho A false z := by
  obtain ⟨z, r, t, j⟩ := agree_generators c c1 cm
  refine ⟨z, generate (fun A => c A = z - rho A false z) ?_ ?_ ?_ r t j⟩
  · simp [c1]
  · intro A B a b
    rw [cm,a,b,rho_sub,comp]
    abel
  · intro A ha
    have eq := cm A⁻¹ A
    rw [inv_mul_cancel, c1, ha, rho_sub, ← comp, inv_mul_cancel, rho_one] at eq
    exact eq_sub_iff_add_eq.mpr (by
      rw [← add_sub_assoc] at eq
      exact sub_eq_zero.mp eq.symm)

theorem agree_sign (w z : E) (b : Bool)
    (h : ∀ A : L, w + rho 1 b (z - rho A false z) =
      z - rho A false z + rho A false w) :
    w = z - rho 1 b z := by
  apply sub_eq_zero.mp
  apply rho_fixed
  intro A
  have he := h A
  rw [rho_sub, ← rho_mul, one_mul] at he
  rw [rho_sub, rho_sub, ← rho_mul, mul_one]
  simp only [Bool.xor_false, Bool.false_xor] at he ⊢
  calc
    _ = (z - rho A false z + rho A false w) - z + rho A b z := by abel
    _ = _ := by rw [← he]; abel

end Cocycle

/-- Crossed homomorphisms trivial on the kernel are rationally principal. -/
theorem principal {G : Type} [Group G] {k : ℕ} (d : Data G k) (f : G → E)
    (mul : ∀ x y, f (x*y) = f x + rho (d.lin x) (d.neg x) (f y))
    (triv : ∀ x, d.N x → f x = 0) :
    ∃ z : E, ∀ x, f x = z - rho (d.lin x) (d.neg x) z := by
  have same (x y : G) (a : d.lin x = d.lin y) (b : d.neg x = d.neg y) :
      f x = f y := by
    have hn : d.N (x⁻¹*y) := by
      simp [d.n_iff,d.lin_mul,d.neg_mul,a,b]
    have h := mul x (x⁻¹*y)
    rw [mul_inv_cancel_left, triv _ hn] at h
    have hz : rho (d.lin x) (d.neg x) 0 = 0 := by
      simpa using rho_nsmul (d.lin x) (d.neg x) 0 (0 : E)
    rw [hz,add_zero] at h
    exact h.symm
  choose s sl sn using d.onto
  have h1 : f (s 1) = 0 := triv _ ((d.n_iff _).mpr ⟨sl 1,sn 1⟩)
  have hm (A B : L) : f (s (A*B)) = f (s A) + rho A false (f (s B)) := by
    rw [same (s (A*B)) (s A*s B) (by rw [d.lin_mul,sl,sl,sl])
      (by simp [d.neg_mul,sn]), mul, sl, sn]
  obtain ⟨z,hz⟩ := Cocycle.agree (fun A => f (s A)) h1 hm
  have hs (g : G) (hg : d.lin g = 1) : f g = z - rho 1 (d.neg g) z := by
    apply Cocycle.agree_sign
    intro A
    have he := same (g*s A) (s A*g) (by simp [d.lin_mul,hg])
      (by simp [d.neg_mul,sn])
    rw [mul, mul, hg, sl, sn, hz] at he
    exact he
  refine ⟨z,?_⟩
  intro x
  let g := (s (d.lin x))⁻¹ * x
  have gl : d.lin g = 1 := by simp [g,d.lin_mul,sl]
  have gn : d.neg g = d.neg x := by simp [g,d.neg_mul,sn]
  have hx := mul (s (d.lin x)) g
  rw [hz, hs g gl, gn, sl, sn, rho_sub, ← Cocycle.compSign] at hx
  rw [show s (d.lin x) * g = x from mul_inv_cancel_left _ _] at hx
  rw [hx]
  abel

/-- The same denominator works after doubling the conjugating vector. -/
theorem bounded_principal (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : E, (∀ A : L, Den m (x - rho A false x)) →
      Den n ((2 : ℕ) • x) := by
  refine ⟨m,hm,?_⟩
  intro x h
  obtain ⟨_,a,_,_,ha⟩ := h Cocycle.rot
  obtain ⟨_,b,_,c,hb⟩ := h Cocycle.turn
  obtain ⟨d,_,_,_,hd⟩ := h Cocycle.swap
  refine ⟨d,a,2*(c+a),2*(b-a),?_⟩
  ext <;>
    simp [Cocycle.rform,Cocycle.tform,Cocycle.jform,Prod.ext_iff,nsmul_eq_mul] at ha hb hd ⊢ <;>
    linarith

end K49
