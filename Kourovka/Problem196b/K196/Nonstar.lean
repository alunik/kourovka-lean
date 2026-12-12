import K196.Basic
import K196.Dimension
import K196.NsAffine
import K196.NsDetect
import K196.NsSplit
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Two proper inclusions in a finite quotient

Clear denominators in a rational function on Q, use the amalgam pushout
to construct an integral translation cocycle, and rescale. The lower near
Frattini property forces the coefficients on the kernel to be fixed under
the image of the lower near Frattini subgroup. Zero sums over that image
then give a splitting of the original function. The dimension lemma shows
that the image lies in the edge image whenever the two relative indices
are at least two and one is larger.
-/

namespace K196

variable {G Q : Type*} [Group G] [Group Q]

namespace Ns

omit [Group Q] in
lemma integer_lift [Finite Q] (z : Q → ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ v : Q → ℤ, ∀ q, (v q : ℚ) = d * z q := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  have hn : b.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  have h (q : Q) : ∃ y : ℤ, (y : ℚ) = (b.val : ℚ) * z q := by
    obtain ⟨y, hy⟩ := hb q
    exact ⟨y, by simpa only [Algebra.smul_def, eq_intCast] using hy⟩
  exact ⟨(b.val : ℚ), Int.cast_ne_zero.mpr hn, fun q => Classical.choose (h q),
    fun q => Classical.choose_spec (h q)⟩

lemma rational_cocycle [Finite Q] {A : Bool → Subgroup G} (hA : ProperAmalgam A)
    (π : G →* Q) (z : Q → ℚ)
    (hz : ∀ q : Q, ∀ d ∈ (edge A).map π, z (q*d) = z q) :
    ∃ c : G → Q → ℚ, (∀ g h q, c (g*h) q = c g q + c h (q * π g)) ∧
      (∀ g ∈ A true, ∀ q, c g q = 0) ∧
      (∀ g ∈ A false, ∀ q, c g q = z (q * π g) - z q) ∧
      (∀ k : G, π k = 1 → ∀ q : Q, ∀ x ∈ (lower G).map π, c k (q*x) = c k q) := by
  obtain ⟨d, hd, v, hv⟩ := integer_lift z
  have he (q : Q) (a : G) (ha : a ∈ A true ⊓ A false) : v (q * π a) = v q := by
    apply (Int.cast_inj (α := ℚ)).mp
    rw [hv, hv, hz q (π a) ⟨a, ha, rfl⟩]
  obtain ⟨c, hc, ht, hf⟩ := cocycle_exists hA π v he
  refine ⟨fun g q => d⁻¹ * (c g q : ℚ), ?_, ?_, ?_, ?_⟩
  · intro g h q
    dsimp only
    rw [hc, Int.cast_add, mul_add]
  · intro g hg q
    dsimp only
    rw [ht g hg, Int.cast_zero, mul_zero]
  · intro g hg q
    dsimp only
    rw [hf g hg, Int.cast_sub, hv, hv, ← mul_sub, inv_mul_cancel_left₀ hd]
  · intro k hk q x hx
    dsimp only
    rw [cocycle_fixed π c hc k hk q x hx]

end Ns

theorem nonstar [Finite Q] {A : Bool → Subgroup G} (hA : ProperAmalgam A)
    (π : G →* Q) (hp : Function.Surjective π)
    (hbig : ∀ i, (edge A).map π < (A i).map π)
    (hthree : ∃ i, 2 < ((edge A).map π).relIndex ((A i).map π)) :
    (lower G).map π ≤ (edge A).map π := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let L := (lower G).map π
  let : L.Normal := Subgroup.Normal.map lower_normal π hp
  let : Fintype L := Fintype.ofFinite L
  refine ns_dim L _ _ _ (hbig true) (hbig false) ?_ ?_
  · obtain ⟨i, hi⟩ := hthree
    cases i
    · exact Or.inr hi
    · exact Or.inl hi
  · intro z hz hz₀
    obtain ⟨c, hc, ha, hb, hfix⟩ := Ns.rational_cocycle hA π z hz
    exact Ns.split_fixed L hA π hp z hz₀ c hc ha hb hfix

end K196
