import K739.Arithmetic
import K739.Bridge
import K739.Detection
import K739.Projective
import K739.Regular

namespace K739

/-- The arithmetic test for the abelianization of the kernel at every parameter. -/
theorem mennicke {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s ≠ 0) :
    Finite (Abelianization (quotientMap s hs).ker) ↔ delta p s.val (2 / s).val ≠ 0 := by
  let : Group.FG (Pres p s.val (2 / s).val) :=
    Group.fg_of_surjective (PresentedGroup.mk_surjective _)
  have ha := quotientMap_a s hs
  have hb := quotientMap_b s hs
  exact (regular_iff _ (detect_pairs _ ha hb (affine_of_fix s hs))).trans
    ((principal_iff_test _ ha hb).trans (delta_iff p s.val (2 / s).val).symm)

end K739
