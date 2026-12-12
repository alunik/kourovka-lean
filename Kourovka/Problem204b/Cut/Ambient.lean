import Cut.Group
import Cut.Coordinates
import Cut.Criterion
import Cut.Base
import Cut.Signs
import Cut.Mixed

namespace Cut

theorem fourth_pow (x : G) : fourth x = x ^ 4 := by
  simp only [fourth, pow_succ, pow_zero, one_mul]

private theorem pow9_as (x : G) : x ^ 9 = fourth x * fourth x * x := by
  simp only [fourth, pow_succ, pow_zero, one_mul, mul_assoc]

private theorem inc_mul (n m : N) : inc n * inc m = inc (n*m) := by
  change (⟨n * act .o .o m,.o,.o⟩ : G) = ⟨n*m,.o,.o⟩
  rw [act_o_o]

theorem inc_ninth (n : N) : inc n ^ 9 = 1 := by
  have ha : (n*n*n).a = 0 := S_diag n.a
  have h : inc n ^ 3 = inc (n*n*n) := by
    simp only [pow_succ,pow_zero,one_mul,inc_mul]
  rw [show 9 = 3 * 3 by rfl, pow_mul, h]
  simp only [pow_succ,pow_zero,one_mul,inc_mul,cube_zero _ ha] <;> rfl

private theorem goodBase (n : N) : Good (inc n) := by
  obtain ⟨u, hu⟩ := base n
  rw [fourth_pow] at hu
  exact good9 (inc_ninth n) (conj_of_intertwine hu)

private theorem goodSign (n : N) (s : Sign) (hs : s ≠ .o) :
    Good (⟨n,s,.o⟩ : G) := by
  let g : G := ⟨n,s,.o⟩
  obtain ⟨u, hu⟩ := signCase n s hs
  have h13 : thirteenth g = g^13 := by
    simp only [thirteenth,fourth,pow_succ,pow_zero,one_mul,mul_assoc]
  refine ⟨?_, ?_⟩
  · change g ^ 18 = 1
    rw [show 18 = 9+9 by rfl, pow_add, pow9_as]
    exact signOrder n s
  · change u * g = thirteenth g * u at hu
    rw [h13] at hu
    exact conj_of_intertwine hu

private theorem goodLift (n : N) : Good (liftR n) := by
  obtain ⟨h,hh⟩ := mixed n
  rw [fourth_pow] at hh
  refine good9 ?_ (conj_of_intertwine hh)
  rw [pow9_as]
  exact mixedOrder mul_assoc cube_zero n

private theorem goodPos (n : N) (s : Sign) : Good (⟨n,s,.p⟩ : G) := by
  have ht : ∀ s : Sign, ∃ t : Sign, smulS t s = twist .p t := by decide
  obtain ⟨t,ht⟩ := ht s
  refine good_conj ?_ (goodLift (act t .o n))
  apply conj_of_intertwine (c := ⟨1,t,.o⟩)
  change (⟨(1:N) * act t .o n, smulS t s, .p⟩ : G) =
    ⟨act t .o n * act .o .p 1, twist .p t, .p⟩
  have h : act .o .p 1 = 1 := by
    apply mul_left_cancel (a := act .o .p 1)
    rw [← act_mul, one_mul, mul_one]
  rw [one_mul,h,mul_one,ht]

theorem ambient_good (g : G) : Good g := by
  rcases g with ⟨n,s,r⟩
  cases r with
  | o =>
    by_cases hs : s = .o
    · subst s; exact goodBase n
    · exact goodSign n s hs
  | p => exact goodPos n s
  | q =>
    apply good_inv
    let g : G := ⟨n,s,.q⟩
    have h : rmulR .q (g⁻¹).r = .o := congrArg G.r (mul_inv_cancel g)
    have cancel : ∀ t : Rot, rmulR .q t = .o → t = .p := by decide
    have hp := cancel _ h
    change Good (⟨(g⁻¹).n,(g⁻¹).s,(g⁻¹).r⟩ : G)
    rw [hp]
    apply goodPos

theorem ambient_cut : IsCut G := cut_of_good ambient_good
end Cut
