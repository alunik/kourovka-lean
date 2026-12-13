import K1715.Model

namespace K1715.Machine
variable {n : ℕ} {f : Raw n}

private def checkPoints (j : ℕ) (x : Cert f) : Bool :=
  decide (∀ z : Point n j, ∀ i, rawEval j z (x.a i) = z i)

private theorem checkPoints_iff (j : ℕ) (x : Cert f) :
    checkPoints j x = true ↔ probe j x.val = id := by
  simp only [checkPoints, decide_eq_true_eq, rawEval_eq, x.spec.1]
  exact ⟨fun h => funext fun z => funext (h z), fun h z i => congrFun (congrFun h z) i⟩

def passes (j : ℕ) : Machine f → Bool :=
  Quotient.lift (checkPoints j) (by
    intro x y e
    change x.val = y.val at e
    apply Bool.eq_iff_iff.mpr
    rw [checkPoints_iff, checkPoints_iff, e])

theorem passes_iff (j : ℕ) (x : Machine f) : passes j x = true ↔ probe j x.realize = id := by
  refine Quotient.inductionOn x ?_
  exact checkPoints_iff j

def kernel (f : Raw n) (j : ℕ) : Subgroup (Machine f) where
  carrier := {x | passes j x = true}
  one_mem' := (passes_iff j _).mpr (by rw [realize_one, probe_one])
  mul_mem' {x y} hx hy := (passes_iff j _).mpr (by
    rw [realize_mul, probe_mul, (passes_iff j x).mp hx, (passes_iff j y).mp hy]
    rfl)
  inv_mem' {x} hx := (passes_iff j _).mpr (by
    rw [realize_inv]
    simpa only [mul_one] using probe_match (g := x.realize) (h := 1) j
      (((passes_iff j x).mp hx).trans (probe_one j).symm))

def tests (f : Raw n) : Tests (Machine f) where
  H := kernel f
  mem j x := inferInstanceAs (Decidable (passes j x = true))
  sep x h := injective ((probe_sep x.realize fun j => (passes_iff j _).mp (h j)).trans
    realize_one.symm)

theorem mem_tests (j : ℕ) (x : Machine f) :
    x ∈ (tests f).H j ↔ probe j x.realize = id := passes_iff j x

theorem match_tests (j : ℕ) (x y : Machine f)
    (h : probe j x.realize = probe j y.realize) : x⁻¹ * y ∈ (tests f).H j := by
  rw [mem_tests, realize_mul, realize_inv]
  exact probe_match j h

end K1715.Machine
