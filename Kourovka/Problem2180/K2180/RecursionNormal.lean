import K2180.RecursionChildLift

/-!
# Normalized free occurrence in one recurring class of sites
-/
namespace K2180.Recursion.Child
open Local Arena History Ports Set
open K2179.Localized (Site chart)
noncomputable section

variable {A : Base.Alphabet} {C U : Sites} {α δ : Type}
  {z z' : State A C α} {s : U.T ⊆ C.T}

def single (r : Line) : Unit → Line := fun _ => r

/-- The old parameter acts in the distinguished coordinates by q.
Only one free terminal is retained. All other terminals can have been
assigned arbitrary previously stored maps. -/
structure Normal (z : State A C α) (s : U.T ⊆ C.T) (δ : Type) where
  D : Chart
  F : Chart
  e : δ → Chart
  ℓ : Chart
  setup : Setup e (fun _ : Unit => ℓ)
  q : U.T → Line
  r : U.T → Line
  regular : Regular (C := U) r
  acts : ∀ p x, restrict s z.value p (D x) = F (q p x)
  sol : ∀ p, Solution e (fun _ : Unit => ℓ) (single (r p)) (q p)

namespace Normal
variable (B : Normal z s δ)

def path (w : List δ) : Chart := slot B.e (fun _ : Unit => B.ℓ) (w,())

theorem sep : Separated B.path :=
  fun _ _ _ _ h => congrArg Prod.fst (B.setup.sep h)

theorem sep_box (b : Chart) : Separated (fun w => b.comp (B.path w)) :=
  fun _ _ _ _ h => B.sep (b.inj h)

def binding : Binding z s (List δ) where
  input w := B.D.comp (B.path w)
  output w := B.F.comp (B.path w)
  ins := B.sep_box _
  outs := B.sep_box _
  value := B.r
  regular := B.regular
  acts p w x := by
    change restrict s z.value p (B.D (slot B.e (fun _ : Unit => B.ℓ) (w,()) x)) = _
    rw [B.acts,(B.sol p).at_slot]
    rfl

def child := B.binding.child

def newQ (v : U.T → Line) (p : U.T) : Line :=
  change B.setup (single (B.r p)) (single (v p)) (B.q p)

/-- The full signed output ratio at the edited parameter. -/
theorem program_eq (v : U.T → Line) (p : U.T) :
    B.binding.program v p =
      B.F.put (B.newQ v p * (B.q p)⁻¹) * restrict s z.value p := by
  unfold Binding.program
  apply congrArg (· * restrict s z.value p)
  have h : B.newQ v p * (B.q p)⁻¹ =
      solve B.setup (fun _ => v p * (B.r p)⁻¹) := by
    simp only [newQ,change,single,mul_inv_cancel_right]
  rw [h]
  ext x
  by_cases hx : x ∈ range B.F
  · obtain ⟨y,rfl⟩ := hx
    rw [Chart.put_on]
    by_cases hy : Hit (slot B.e (fun _ : Unit => B.ℓ)) y
    · obtain ⟨⟨w,⟨⟩⟩,t,rfl⟩ := hy
      rw [solve_on]
      exact paste_on B.binding.outs (fun _ => v p * (B.r p)⁻¹) w t
    rw [solve_off _ _ hy]
    apply paste_off
    rintro ⟨w,t,ht⟩
    exact hy ⟨(w,()),t,B.F.inj ht⟩
  rw [Chart.put_off _ _ hx]
  apply paste_off
  rintro ⟨w,t,ht⟩
  exact hx ⟨B.path w t,ht⟩

theorem new_on (v : U.T → Line) (p : U.T) (x : ℝ) :
    B.binding.program v p (B.D x) = B.F (B.newQ v p x) := by
  rw [B.program_eq]
  change B.F.put (B.newQ v p * (B.q p)⁻¹) (restrict s z.value p (B.D x)) = _
  rw [B.acts,Chart.put_on]
  change B.F (B.newQ v p ((B.q p).symm (B.q p x))) = _
  rw [OrderIso.symm_apply_apply]

def assign (v : U.T → Line) (hv : Regular (C := U) v) :
    Normal (B.binding.next v hv) s δ where
  D := B.D
  F := B.F
  e := B.e
  ℓ := B.ℓ
  setup := B.setup
  q := B.newQ v
  r := v
  regular := hv
  acts p x := by
    change restrict s (put s z.value (B.binding.program v)) p (B.D x) = _
    rw [put_selected,B.new_on]
  sol p := change_solution B.setup (single (v p)) (B.sol p)

theorem change_child (v : U.T → Line) (hv : Regular (C := U) v) :
    B.child.change v hv = (B.assign v hv).child :=
  B.binding.change_child v hv

variable {w u v : Word A.d}

/-- Fixed chart transports reveal the current free parameter on the
parent's macroscopic coordinates in the selected class. -/
theorem read_child (hw : z.read w)
    (hu : ∀ p : U.T, ∀ x, eval z.m.s u (chart p (z.port x)) =
      chart p (z.port (B.D (B.ℓ x))))
    (hv : ∀ p : U.T, ∀ x, eval z.m.s v (chart p (z.port x)) =
      chart p (z.port (B.F (B.ℓ x)))) :
    B.child.read (Access.exposeWord w u v) := by
  intro p x
  change eval z.m.s (Access.exposeWord w u v) (chart p (z.port x)) =
    chart p (z.port (B.r p x))
  rw [Access.eval_expose]
  apply (eval z.m.s v).injective
  change eval z.m.s v ((eval z.m.s v).symm
    (eval z.m.s w (eval z.m.s u (chart p (z.port x))))) = _
  rw [OrderIso.apply_symm_apply,hu,hv]
  refine (hw ⟨p,s p.property⟩ _).trans ?_
  change chart p (z.port (restrict s z.value p (B.D (B.ℓ x)))) = _
  rw [B.acts,(B.sol p).terminal ()]
  rfl

theorem access_on (hw : z.read w) (p : U.T) (x : ℝ) :
    eval z.m.s w (chart p (z.port (B.D x))) = chart p (z.port (B.F (B.q p x))) := by
  refine (hw ⟨p,s p.property⟩ _).trans ?_
  exact congrArg (fun y => chart p (z.port y)) (B.acts p x)

end Normal
#print axioms Normal.read_child
#print axioms Normal.change_child
#print axioms Normal.program_eq
end
end K2180.Recursion.Child
