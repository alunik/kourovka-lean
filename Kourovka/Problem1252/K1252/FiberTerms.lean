import K1252.Fiber

/-! An ℓ-term on a fixed base chain induces ordinary ℓ-terms on edge labels. -/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {D : Type} [LinearOrder D] {G : Type} {ι κ : Type}

/-- Pair an edge labeling with its underlying base permutations. -/
def lift (X : ι → Perm D) (a : D × ι → G) : ι → Wreath D G :=
  fun i => ⟨X i, fun v => a (v,i)⟩

theorem lift_injective (X : ι → Perm D) : Function.Injective (lift (G := G) X) := by
  intro a b h
  funext e
  exact congrArg (fun z : Wreath D G => z.label e.1) (congrFun h e.2)

/-- Follow base endpoints, retaining a lattice operation only at equal endpoints. -/
def edgeTerm (X : ι → Perm D) : Term ι → D → Term (D × ι)
  | .var i, v => .var (v,i)
  | .one, _ => .one
  | .mul s t, v => .mul (edgeTerm X s v) (edgeTerm X t (act v (s.eval X)))
  | .inv s, v => .inv (edgeTerm X s (act v (s.eval X)⁻¹))
  | .sup s t, v =>
      if act v (s.eval X) < act v (t.eval X) then edgeTerm X t v
      else if act v (t.eval X) < act v (s.eval X) then edgeTerm X s v
      else .sup (edgeTerm X s v) (edgeTerm X t v)
  | .inf s t, v =>
      if act v (s.eval X) < act v (t.eval X) then edgeTerm X s v
      else if act v (t.eval X) < act v (s.eval X) then edgeTerm X t v
      else .inf (edgeTerm X s v) (edgeTerm X t v)

def deriv (X : ι → Perm D) (T : κ → Term ι) : D × κ → Term (D × ι) :=
  fun e => edgeTerm X (T e.2) e.1

variable [Group G] [Lattice G]

@[simp] theorem eval_base (X : ι → Perm D) (a : D × ι → G) (t : Term ι) :
    (t.eval (lift X a)).base = t.eval X := by
  induction t <;> simp_all [Term.eval, lift]

theorem eval_label (X : ι → Perm D) (a : D × ι → G) (t : Term ι) (v : D) :
    (t.eval (lift X a)).label v = (edgeTerm X t v).eval a := by
  induction t generalizing v with
  | var i => rfl
  | one => rfl
  | mul s t ih jh => simp only [Term.eval, Wreath.label_mul, eval_base, edgeTerm, ih, jh]
  | inv s ih => simp only [Term.eval, Wreath.label_inv, eval_base, edgeTerm, ih]
  | sup s t ih jh =>
    change (Wreath.join (s.eval _) (t.eval _)).label _ = _
    simp only [Wreath.join, eval_base, ih, jh, edgeTerm]
    split_ifs <;> rfl
  | inf s t ih jh =>
    change (Wreath.meet (s.eval _) (t.eval _)).label _ = _
    simp only [Wreath.meet, eval_base, ih, jh, edgeTerm]
    split_ifs <;> rfl

theorem run_lift (T : κ → Term ι) (X : ι → Perm D) (a : D × ι → G) :
    run T (lift X a) = lift (run T X) (run (deriv X T) a) := by
  funext i
  exact Wreath.ext (eval_base X a (T i)) (funext (eval_label X a (T i)))

theorem split_deriv {T : κ → Term ι} {S : ι → Term κ} (h : Split T S) (X : ι → Perm D) :
    Split (deriv X T) (deriv (run T X) S) := by
  intro A _ _ _ _ a
  apply lift_injective X
  have hr := h (lift X a)
  rw [run_lift, run_lift, h X] at hr
  exact hr

/-- Re-coordinate the fibers by the vertex function c. -/
def gauge (X : ι → Perm D) (c : D → G) (a : D × ι → G) : D × ι → G :=
  fun e => (c e.1)⁻¹ * a e * c (act e.1 (X e.2))

omit [Lattice G] in
theorem gauge_one (X : ι → Perm D) (a : D × ι → G) :
    gauge X (fun _ => 1) a = a := by
  funext e
  simp [gauge]

omit [Lattice G] in
theorem gauge_mul (X : ι → Perm D) (a : D × ι → G) (c d : D → G) :
    gauge X d (gauge X c a) = gauge X (fun v => c v * d v) a := by
  funext e
  simp [gauge, mul_assoc]

omit [Lattice G] in
theorem lift_gauge (X : ι → Perm D) (a : D × ι → G) (c : D → G) :
    let C : Wreath D G := ⟨1,c⟩
    lift X (gauge X c a) = fun i => C⁻¹ * (lift X a i) * C := by
  intro C
  funext i
  apply Wreath.ext
  · simp [lift, C]
  · funext v; simp [lift, C, gauge]

variable [MulLeftMono G] [MulRightMono G]

theorem eval_conjugate (x : ι → G) (g : G) (t : Term ι) :
    t.eval (fun i => g⁻¹ * x i * g) = g⁻¹ * t.eval x * g := by
  induction t with
  | var _ => rfl
  | one => simp [Term.eval]
  | mul s t ih jh => simp only [Term.eval, ih, jh]; group
  | inv s ih => simp only [Term.eval, ih]; group
  | sup s t ih jh => simp only [Term.eval, ih, jh, mul_sup, sup_mul]
  | inf s t ih jh => simp only [Term.eval, ih, jh, mul_inf, inf_mul]

theorem run_gauge (T : κ → Term ι) (X : ι → Perm D) (a : D × ι → G) (c : D → G) :
    run (deriv X T) (gauge X c a) = gauge (run T X) c (run (deriv X T) a) := by
  apply lift_injective (run T X)
  rw [← run_lift, lift_gauge, lift_gauge, ← run_lift]
  exact funext fun i => eval_conjugate _ _ (T i)

end K1252.Fiber
