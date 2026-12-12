import Kourovka1490.DiamondPower

/-! # Two boundary terms in the Jacobi expansion of a singleton string -/

namespace Kourovka1490.Terminal

open Diamond

variable {L F : Type*} [LieRing L] [Field F] [LieAlgebra F L]
  {X Y u v w z : L} {n : ℕ}

lemma e_add (X u : L) (a b : ℕ) :
    E X u (a+b) = E X (E X u a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,E_step,ih,E_step]

lemma e_succ (X u : L) (i : ℕ) :
    E X u (i+1) = E X ⁅u,X⁆ i := by
  rw [Nat.add_comm i 1,e_add]
  rfl

lemma e_smul (X u : L) (s : F) (i : ℕ) :
    E X (s • u) i = s • E X u i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [E_step,ih,smul_lie,E_step]

lemma e_zero (X : L) (i : ℕ) : E X 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [E_step,ih,zero_lie]

lemma e_nonzero {i : ℕ} (h : E X u i ≠ 0) : u ≠ 0 := by
  intro hu
  exact h (by rw [hu,e_zero])

lemma e_move (X Y u : L) (s : F) (i : ℕ)
    (h : ∀ k < i, ⁅E X u k,Y⁆ = 0) : E (X+s • Y) u i = E X u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [E_step,ih (fun k hk => h k (by omega)),lie_add,lie_smul,h i (by omega),
      smul_zero,add_zero,E_step]

/-- Only the first and last slots can receive Y. -/
lemma ends (F : Type*) [Field F] [LieAlgebra F L] (X Y v : L) (n : ℕ)
    (h : ∀ k, 1 ≤ k → k < n+1 → ⁅E X v k,Y⁆ = 0) :
    ⁅v,E X Y (n+1)⁆ = E X ⁅v,Y⁆ (n+1) +
      (-1:F)^(n+1) • ⁅E X v (n+1),Y⁆ := by
  induction n generalizing v with
  | zero =>
    change ⁅v,⁅Y,X⁆⁆ = ⁅⁅v,Y⁆,X⁆ + (-1:F)^1 • ⁅⁅v,X⁆,Y⁆
    rw [jac,pow_one,neg_one_smul,sub_eq_add_neg]
  | succ n ih =>
    have h1 : ⁅⁅v,X⁆,Y⁆ = 0 := h 1 le_rfl (by omega)
    have h2 (k : ℕ) (hk : 1 ≤ k) (hk' : k < n+1) : ⁅E X ⁅v,X⁆ k,Y⁆ = 0 := by
      rw [← e_succ,h (k+1) (by omega) (by omega)]
    rw [E_step X Y (n+1),jac,ih v (fun k hk hk' => h _ hk (by omega)),
      h (n+1) (by omega) (by omega),smul_zero,add_zero,ih ⁅v,X⁆ h2,h1,e_zero,zero_add,
      ← e_succ X v (n+1),E_step X ⁅v,Y⁆ (n+1),pow_succ _ (n+1),mul_neg_one,
      neg_smul,sub_eq_add_neg]

/-- Only the first and second slots can receive Y. -/
lemma front (F : Type*) [Field F] [LieAlgebra F L] (X Y u : L) (n : ℕ)
    (h : ∀ k, 2 ≤ k → k ≤ n+1 → ⁅E X u k,Y⁆ = 0) :
    ⁅u,E X Y (n+1)⁆ = E X ⁅u,Y⁆ (n+1) -
      ((n+1:ℕ):F) • E X ⁅⁅u,X⁆,Y⁆ n := by
  induction n with
  | zero =>
    change ⁅u,⁅Y,X⁆⁆ = ⁅⁅u,Y⁆,X⁆ - ((1:ℕ):F) • ⁅⁅u,X⁆,Y⁆
    rw [jac,Nat.cast_one,one_smul]
  | succ n ih =>
    have h2 (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n+1) : ⁅E X ⁅u,X⁆ k,Y⁆ = 0 := by
      rw [← e_succ,h (k+1) (by omega) (by omega)]
    rw [E_step X Y (n+1),jac,ih (fun k hk hk' => h _ hk (by omega)),
      ends F X Y ⁅u,X⁆ n (fun k hk hk' => h2 k hk hk'.le),
      h2 (n+1) (by omega) le_rfl,smul_zero,add_zero,sub_lie,smul_lie,
      ← E_step X ⁅u,Y⁆ (n+1),← E_step X ⁅⁅u,X⁆,Y⁆ n,Nat.cast_succ (n+1),add_smul,one_smul]
    abel

lemma pair_zero [Module.Finite F L] {U : Submodule F L} (q : Pair U X Y)
    (hd : 2 ≤ Module.finrank F U)
    {a b : F} (he : a • X + b • Y = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra hn
    apply (q.shear (a⁻¹*b)).swap.second_ne hd
    have e := congrArg (fun z : L => a⁻¹ • z) he
    simpa only [smul_add,smul_smul,inv_mul_cancel₀ hn,one_smul,smul_zero] using e
  rw [ha,zero_smul,zero_add] at he
  exact ⟨ha,(smul_eq_zero.mp he).resolve_right (q.second_ne hd)⟩

lemma two_slots [Module.Finite F L] {U : Submodule F L} {a b c d : F}
    (q : Pair U ⁅E X z n,X⁆ ⁅E X z n,Y⁆) (hd : 2 ≤ Module.finrank F U)
    (hx : ⁅w,X⁆ = b • z) (hy : ⁅w,Y⁆ = a • z)
    (ux : ⁅u,X⁆ = d • w) (uy : ⁅u,Y⁆ = c • w)
    (hq : ⁅E X Y (n+1),Y⁆ = 0)
    (h1 : ∀ k, 1 ≤ k → k < n+1 → ⁅E X w k,Y⁆ = 0)
    (h2 : ∀ k, 2 ≤ k → k ≤ n+1 → ⁅E X u k,Y⁆ = 0) :
    c*a = 0 ∧ c*((-1:F)^(n+1))*b - (c*b-((n+1:ℕ):F)*d*a) = 0 := by
  have hw : ⁅w,E X Y (n+1)⁆ = a • ⁅E X z n,X⁆ +
      ((-1:F)^(n+1)*b) • ⁅E X z n,Y⁆ := by
    rw [ends F X Y w n h1,hy,e_succ X w n,hx,e_smul,e_smul,smul_lie,smul_smul,E_step]
  have hu : ⁅u,E X Y (n+1)⁆ = (c*b-((n+1:ℕ):F)*d*a) • E X z n := by
    rw [front F X Y u n h2,uy,ux,smul_lie,hy,e_smul,e_succ X w n,hx,e_smul,
      e_smul,e_smul]
    module
  have h : ⁅u,⁅E X Y (n+1),Y⁆⁆ = 0 := by rw [hq,lie_zero]
  rw [jac,hu,uy,smul_lie,smul_lie,hw] at h
  apply pair_zero q hd
  convert neg_eq_zero.mpr h using 1
  module

lemma scalar_step {a b c d : F} (hp : (2:F) ≠ 0) (hn : ((n+1:ℕ):F) ≠ 0)
    (hb : a = 0 → b ≠ 0) (hd : c = 0 → d ≠ 0)
    (h : c*a = 0 ∧ c*((-1:F)^(n+1))*b - (c*b-((n+1:ℕ):F)*d*a) = 0) :
    a = 0 ∧ (n % 2 = 0 → c = 0) := by
  obtain ⟨he,h⟩ := h
  have ha : a = 0 := by
    by_contra ha
    have hc := (mul_eq_zero.mp he).resolve_right ha
    simp only [hc,zero_mul,zero_sub,neg_neg] at h
    exact mul_ne_zero (mul_ne_zero hn (hd hc)) ha h
  refine ⟨ha,?_⟩
  intro heven
  have hpow : (-1:F)^(n+1) = -1 := by
    rw [show n+1 = 2*(n/2)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
  rw [hpow,ha,mul_zero,sub_zero] at h
  have e : 2*(c*b) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hp)).resolve_right (hb ha)

end Kourovka1490.Terminal
