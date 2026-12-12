import Kourovka1489.WeightsFusion

/-!
# The last change of kernel in a singleton string

Let Y kill the last transition into the generator u just before a double.
Assume w is the last singleton on which Y acts nontrivially, n+1 steps
before u. The two words F = [Y,X^n], [F,X] evaluated on w and its
predecessor detect two independent vectors in one of the early degrees.
This argument works over the original field and does not require X to act
nontrivially on the entire string.
-/

namespace Kourovka1489.Weights

open Kourovka1489.Actions

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {X Y v w e a b : L} {p n : ℕ}

/-- Only the last placement can contribute. -/
theorem tail_chain (h : ∀ q < n, ⁅chain X e q,Y⁆ = 0) :
    ⁅e,chain X Y n⁆ = ((-1:F)^n) • ⁅chain X e n,Y⁆ := by
  induction n generalizing e with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    have hz : ⁅e,chain X Y n⁆ = 0 := kill_chain (fun q hq => h q (by omega))
    have h' : ∀ q < n, ⁅chain X ⁅e,X⁆ q,Y⁆ = 0 := by
      intro q hq
      rw [← chain_head]
      exact h _ (by omega)
    change ⁅e,⁅chain X Y n,X⁆⁆ = _
    rw [right_commutator, hz, zero_lie, zero_sub, ih h', chain_head, pow_succ,
      mul_neg_one, neg_smul]

/-- If the first action has a nonzero a-coordinate and the second has
only a b-coordinate, dimension one forces the second action to vanish. -/
theorem force_zero {V : Submodule F L} [Module.Finite F V] {A B : L} {r c d : F}
    (hV : Module.finrank F V ≤ 1) (ha : A ∈ V) (hb : B ∈ V)
    (hind : ∀ j : F, a ≠ j • b) (hr : r ≠ 0)
    (hA : ⁅w,A⁆ = r • a - c • b) (hB : ⁅w,B⁆ = d • b) : B = 0 := by
  have hnot (j : F) : ⁅w,A⁆ ≠ j • b := by
    intro he
    rw [hA] at he
    have hm : r • a = (j+c) • b := by rw [add_smul, ← he, sub_add_cancel]
    apply hind (r⁻¹*(j+c))
    rw [mul_smul, ← hm, inv_smul_smul₀ hr]
  by_contra hne
  obtain ⟨k,hk⟩ := multiple hV ha hb hne
  apply hnot (k*d)
  rw [hk, lie_smul, hB, smul_smul]

theorem predecessor_chain {r : F} (hvx : ⁅v,X⁆ = r • w) (hvy : ⁅v,Y⁆ = 0)
    (hw : ∀ q ≤ n, ⁅w,chain X Y q⁆ = chain X e q) :
    ⁅v,chain X Y (n+1)⁆ = (-((n:F)+1)*r) • chain X e n := by
  induction n with
  | zero =>
    have hy : ⁅w,Y⁆ = e := hw 0 le_rfl
    change ⁅v,⁅Y,X⁆⁆ = (-(((0:ℕ):F)+1)*r) • e
    rw [right_commutator, hvy, zero_lie, zero_sub, hvx, smul_lie, hy]
    simp
  | succ n ih =>
    have hw' := hw (n+1) le_rfl
    change ⁅v,⁅chain X Y (n+1),X⁆⁆ = _
    rw [right_commutator, ih (fun q hq => hw q (by omega)), hvx, smul_lie, smul_lie, hw']
    change (-((n:F)+1)*r) • chain X e (n+1) - r • chain X e (n+1) = _
    rw [← sub_smul, Nat.cast_succ]
    congr 1
    ring

variable {W : ℕ → Submodule F L} [∀ j, Module.Finite F (W j)]

/-- The last change strictly inside the string is impossible. -/
theorem no_interior_change [CharP F p] (h : Homogeneous W)
    (hx : X ∈ W 1) (hy : Y ∈ W 1) (hp : n+2 < p)
    (h₁ : Module.finrank F (W (n+2)) ≤ 1) (h₂ : Module.finrank F (W (n+3)) ≤ 1)
    {c r t : F} (hwx : ⁅w,X⁆ = c • e) (hwy : ⁅w,Y⁆ = e)
    (hvx : ⁅v,X⁆ = r • w) (hvy : ⁅v,Y⁆ = t • w) (hv : ⁅v,X⁆ ≠ 0 ∨ ⁅v,Y⁆ ≠ 0)
    (htail : ∀ q < n, ⁅chain X e q,Y⁆ = 0)
    (hu : chain X e n ≠ 0) (hb : ⁅chain X e n,Y⁆ ≠ 0)
    (hind : ∀ j : F, ⁅chain X e n,X⁆ ≠ j • ⁅chain X e n,Y⁆)
    (hz : ⁅⁅v,chain X Y n⁆,Y⁆ = 0) : False := by
  let u := chain X e n
  let f := chain X Y n
  let a := ⁅u,X⁆
  let b := ⁅u,Y⁆
  let l := c*(-1:F)^n
  have hm : f ∈ W (n+1) := by
    rw [Nat.add_comm]
    exact h.chain_mem hx hy n
  have hs (q : ℕ) (hq : q ≤ n) : ⁅w,chain X Y q⁆ = chain X e q := by
    rw [head_chain, hwy]
    intro j hj
    rw [hwx, chain_smul, smul_lie, htail j (by omega), smul_zero]
  have hw : ⁅w,f⁆ = u := hs _ le_rfl
  have he : ⁅e,f⁆ = ((-1:F)^n) • b := tail_chain htail
  have hA : ⁅w,⁅f,X⁆⁆ = a - l • b := by
    rw [right_commutator, hw, hwx, smul_lie, he, smul_smul]
  have hB : ⁅w,⁅f,Y⁆⁆ = (1-(-1:F)^n) • b := by
    rw [right_commutator, hw, hwy, he, sub_smul, one_smul]
  have hm₁ := h hm hx
  have hm₂ := h hm hy
  have hzero : ⁅f,Y⁆ = 0 := force_zero h₁ hm₁ hm₂ hind (c := l)
    (one_ne_zero : (1:F) ≠ 0) (by rw [one_smul]; exact hA) hB
  have hvy₀ : ⁅v,Y⁆ = 0 := by
    have htest : ⁅v,⁅f,Y⁆⁆ = 0 := by rw [hzero, lie_zero]
    have hz' : ⁅⁅v,f⁆,Y⁆ = 0 := hz
    rw [right_commutator, hz', zero_sub, hvy, smul_lie, hw, neg_eq_zero] at htest
    have ht := (smul_eq_zero.mp htest).resolve_right hu
    rw [hvy, ht, zero_smul]
  have hr : r ≠ 0 := by
    intro heq
    exact (hv.resolve_right (not_not.mpr hvy₀)) (by rw [hvx, heq, zero_smul])
  have hvf : ⁅v,⁅f,X⁆⁆ = (-((n:F)+1)*r) • u := predecessor_chain hvx hvy₀ hs
  have hA' : ⁅v,⁅⁅f,X⁆,X⁆⁆ = (-((n:F)+2)*r) • a - (-(r*l)) • b := by
    rw [right_commutator, hvf, hvx, smul_lie, smul_lie, hA, smul_sub, smul_smul,
      neg_smul, show -((n:F)+2)*r = -((n:F)+1)*r-r by ring, sub_smul]
    change (-((n:F)+1)*r) • a - (r • a - (r*l) • b) = _
    abel
  have hB' : ⁅v,⁅⁅f,X⁆,Y⁆⁆ = (-((n:F)+1)*r) • b := by
    rw [right_commutator, hvf, hvy₀, smul_lie, zero_lie, sub_zero]
  have hne₁ : (n:F)+1 ≠ 0 := by
    simpa using nat_ne_zero_of_lt (F := F) (by omega : 0 < n+1) (by omega : n+1 < p)
  have hne₂ : (n:F)+2 ≠ 0 := by
    simpa using nat_ne_zero_of_lt (F := F) (by omega : 0 < n+2) hp
  have hm₃ := h hm₁ hx
  have hm₄ := h hm₁ hy
  have hzero' := force_zero h₂ hm₃ hm₄ hind
    (mul_ne_zero (neg_ne_zero.mpr hne₂) hr) hA' hB'
  exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hne₁) hr) hb
    (by rw [← hB', hzero', lie_zero])

end Kourovka1489.Weights
