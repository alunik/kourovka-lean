import K516.Test
import K516.Pack
import K516.Double

/-!
The labels on which the test tuple freely generates are exactly those
on which the chosen deterministic program fails to reach its terminal.
-/

namespace K516.Double
variable (P : Progressions)

private theorem stabilizer (z : J P) (hz : z ∈ U P)
    (he : ((z * b P (code P.τ) : J P) : J P ⧸ V P) = (b P (code P.τ) : J P ⧸ V P)) :
    z = 1 := by
  let g := b P (code P.τ)
  have hv : g⁻¹ * (z * g) ∈ V P := QuotientGroup.eq.mp he.symm
  have e : g * (g⁻¹ * (z * g)) * g⁻¹ = z := by group
  have h := intersection P hv (show g * (g⁻¹ * (z * g)) * g⁻¹ ∈ U P by rwa [e])
  rw [← e,h,mul_one,mul_inv_cancel]

private theorem orbit_iff (x : ℤ) :
    (∃ z ∈ U P, ((z * b P (code P.τ) : J P) : J P ⧸ V P) =
      (b P (code x) : J P ⧸ V P)) ↔ Relation.EqvGen P.step x P.τ := by
  rw [← double_iff P x]
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨z,hz,_,QuotientGroup.eq.mp he,(mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨z,hz,v,hv,he⟩
    exact ⟨z,hz,QuotientGroup.eq.mpr (by rw [he,inv_mul_cancel_left]; exact hv)⟩

theorem tuple_iff (n : ℕ) : Function.Injective (FreeGroup.lift (test P n)) ↔
    ¬ Relation.EqvGen P.step (P.N n) P.τ :=
  (Orbit.tuple_free_iff (V P) (gen P) (b P (code P.τ)) (b P (code (P.N n)))
    (embed_injective P) (stabilizer P)).trans (not_congr (orbit_iff P _))

include P in
theorem linear_freeness : LinearFreenessProblem := by
  let _ := test_countable P
  let _ := test_fp P
  have hk : 2 ≤ Fintype.card (Args P) := by simp only [Args,Fintype.card_option]; omega
  obtain ⟨L,gL,cL,fL,hL,p,q,hp,hq,h⟩ :=
    pack_fintype (test_linear P) hk (test P) (test_words P)
  refine ⟨L,gL,cL,fL,hL,p,q,hp,hq,fun hre => P.nonRE ?_⟩
  exact hre.of_eq fun n => (h n).trans (tuple_iff P n)

end K516.Double
