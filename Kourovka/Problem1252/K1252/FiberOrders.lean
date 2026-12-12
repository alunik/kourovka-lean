import K1252.Descent
import K1252.FiberRefine
import K1252.Signs

/-!
The order refining the base orbit gives an actual lift. Shifting its positive
cone exactly records the local tests at all points of the lift.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber.Tree

variable {κ D : Type} [LinearOrder D] {Y : κ → Perm D} {p : D} (U : Tree Y p)

theorem refinedIso_word [LinearOrder (FreeGroup κ)] [MulRightMono (FreeGroup κ)]
    (hm : Monotone (walk Y p)) (a w : FreeGroup κ) :
    letI := U.basisOrder
    letI := U.basisOrder_right
    U.refinedIso hm (a * w) =
      walk (block Y (U.extend (letterAction U.Basis))) (U.refinedIso hm a) w := by
  let := U.basisOrder
  let := U.basisOrder_right
  let Z := block Y (U.extend (letterAction U.Basis))
  refine wordInd (fun z => ∀ b, U.refinedIso hm (b * z) =
      walk Z (U.refinedIso hm b) z) ?_ ?_ ?_ ?_ w a
  · intro b; simp
  · intro i b; rw [walk_of]; exact U.refinedIso_letter hm b i
  · intro u v hu hv b; rw [← mul_assoc, hv, hu, walk_mul]
  · intro u hu b
    have h := hu (b * u⁻¹)
    rw [inv_mul_cancel_right] at h
    rw [h,walk_cancel]

variable {L : ℕ} {P : PointTest κ} {s : FreeGroup κ → Bool}

theorem refining_mono (hs : Path.Positive s) (hr : ∀ w, p < walk Y p w → s w = true) :
    letI := hs.order
    Monotone (walk Y p) := by
  let := hs.order
  intro a b hab
  change s (a * b⁻¹) ≠ true at hab
  rw [walk_sign]
  exact le_of_not_gt fun h => hab (hr _ h)

theorem stabilizer_left (hs : Path.Positive s)
    (hinv : ∀ w, walk Y p w = p → Path.shift w s = s) :
    letI := hs.order
    letI := U.basisOrder
    MulLeftMono (FreeGroup U.Basis) := by
  let := hs.order
  apply U.basisOrder_left
  intro g a b hg _ _ hab
  change s (a * b⁻¹) ≠ true at hab
  change s (g * a * (g * b)⁻¹) ≠ true
  have h : Path.shift g s (a * b⁻¹) ≠ true := by rw [hinv _ hg]; exact hab
  simpa only [Path.shift, mul_inv_rev, mul_assoc] using h

theorem shift_iff_failure (hs : Path.Positive s) (hl : LocalAt L P)
    (hr : ∀ w, p < walk Y p w → s w = true) (a : FreeGroup κ) :
    letI := hs.order
    letI := hs.right
    letI := U.basisOrder
    letI := U.basisOrder_right
    Path.shift a s ∈ failures L P ↔
      ¬P (block Y (U.extend (letterAction U.Basis))) (U.refinedIso (refining_mono hs hr) a) := by
  let := hs.order
  let := hs.right
  let := U.basisOrder
  let := U.basisOrder_right
  apply mem_failures_iff hl
  intro w _
  rw [← U.refinedIso_word, OrderIso.lt_iff_lt]
  exact hs.lt _ _

theorem goodLift_of_shifts (hs : Path.Positive s) (hl : LocalAt L P)
    (hr : ∀ w, p < walk Y p w → s w = true)
    (hpass : ∀ w, Path.shift w s ∉ failures L P)
    (hinv : ∀ w, walk Y p w = p → Path.shift w s = s) : GoodLift U P := by
  let := hs.order
  let := hs.right
  let := U.basisOrder
  let := U.basisOrder_right
  refine ⟨U.basisOrder,U.basisOrder_right,U.stabilizer_left hs hinv,?_⟩
  intro z
  obtain ⟨a,rfl⟩ := (U.refinedIso (refining_mono hs hr)).surjective z
  exact Classical.byContradiction (fun h => hpass a ((U.shift_iff_failure hs hl hr a).mpr h))

theorem badLift_of_failure (hs : Path.Positive s) (hl : LocalAt L P)
    (hr : ∀ w, p < walk Y p w → s w = true) (hfail : s ∈ failures L P) :
    BadLift U P := by
  let := hs.order
  let := hs.right
  let := U.basisOrder
  let := U.basisOrder_right
  have he : Path.shift 1 s = s := by funext w; simp [Path.shift]
  have h := (U.shift_iff_failure hs hl hr 1).mp (he.symm ▸ hfail)
  let z := U.refinedIso (refining_mono hs hr) 1
  refine ⟨FreeGroup U.Basis, U.basisOrder, letterAction U.Basis, (ofLex z).2, ?_⟩
  intro hd
  exact h (hd (ofLex z).1)

end K1252.Fiber.Tree

#print axioms K1252.Fiber.Tree.goodLift_of_shifts
#print axioms K1252.Fiber.Tree.badLift_of_failure
