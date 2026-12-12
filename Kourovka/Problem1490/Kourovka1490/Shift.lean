import Kourovka1490.Chain
import Kourovka1490.ExcessLead

namespace Kourovka1490.Gap
open Kourovka1489 Kourovka1489.Graded Kourovka1490.Excess
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] [Finite G] {x z : G} {e : ℕ → G}
  {p b M k R : ℕ} {a : ZMod p}

theorem propagate (hp : p.Prime) (hg : IsPGroup p G)
    (hl : ∀ i, b ≤ i → i ≤ M → Line p e i)
    (hs : ∀ i, b ≤ i → e (i+1) = ⁅e i,x⁆)
    (hc : ⁅z,x⁆ ∈ gamma G (M+1))
    (h0 : Lead p e (b+k) ⁅e b,z⁆ a) :
    ∀ i, b ≤ i → i+k ≤ M → ShiftAt p e z k a i := by
  let : Fact p.Prime := ⟨hp⟩
  have lead : ∀ i, b ≤ i → i+k ≤ M → Lead p e (i+k) ⁅e i,z⁆ a := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => h0
    | succ i hi ih =>
      intro hm
      have h := ih (by omega)
      have he := commutation (hl i hi (by omega)).mem h.mem
        (LongPower.gamma_anti G (by omega : i+k+2 ≤ M+1) hc)
      rw [hs i hi, show i+1+k = i+k+1 by omega]
      exact (h.next hg (hl _ (by omega) (by omega)) (hs _ (by omega))).of_quotient_eq he
  intro i hi hm
  exact ⟨chain_order hp hg (fun j hj hj' => hl _ (by omega) (by omega))
    (fun j hj => hs _ (by omega)) (LongPower.gamma_anti G (by omega : i+k ≤ M+1) hc)
    (lead i hi hm).mem, lead i hi hm⟩

theorem shifted (hp : p.Prime) (hg : IsPGroup p G)
    (hM : 2*b+R+6 ≤ M)
    (hl : ∀ i, b ≤ i → i ≤ M → Line p e i)
    (hs : ∀ i, b ≤ i → e (i+1) = ⁅e i,x⁆)
    (hc : ⁅z,x⁆ ∈ gamma G (M+1)) (ht : z ∈ transitionKernel G b)
    (hn : ¬ (∀ y ∈ gamma G b, ⁅y,z⁆ ∈ gamma G (2*b+R+6))) :
    ∃ k, 2 ≤ k ∧ k ≤ b+R+8 ∧ ∃ a : ZMod p, a ≠ 0 ∧
      ∀ i, b ≤ i → i+k ≤ M → ShiftAt p e z k a i := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have ex : ∃ k : ℕ, ⁅e b,z⁆ ∉ gamma G (b+k+1) := by
    refine ⟨b+R+5, ?_⟩
    rw [show b+(b+R+5)+1 = 2*b+R+6 by omega]
    intro he
    exact hn (chain_order hp hg (fun j hj hj' => hl j hj (by omega)) hs
      (LongPower.gamma_anti G (by omega : 2*b+R+6 ≤ M+1) hc) he)
  let k := Nat.find ex
  have hk : ⁅e b,z⁆ ∉ gamma G (b+k+1) := Nat.find_spec ex
  have hk2 : 2 ≤ k := by
    by_contra! h
    exact hk (LongPower.gamma_anti G (by omega : b+k+1 ≤ b+2)
      (ht _ (hl b le_rfl (by omega)).mem))
  have hk' : k ≤ b+R+5 := by
    apply Nat.find_min' ex
    rw [show b+(b+R+5)+1 = 2*b+R+6 by omega]
    exact fun he => hn (chain_order hp hg (fun j hj hj' => hl j hj (by omega)) hs
      (LongPower.gamma_anti G (by omega : 2*b+R+6 ≤ M+1) hc) he)
  have hmem : ⁅e b,z⁆ ∈ gamma G (b+k) := by
    have h := not_not.mp (Nat.find_min ex (show k-1 < k by omega))
    rwa [show b+(k-1)+1 = b+k by omega] at h
  obtain ⟨a,ha,h⟩ := (hl (b+k) (by omega) (by omega)).exists_nonzero hg hmem hk
  exact ⟨k,hk2,by omega,a,ha,propagate hp hg hl hs hc h⟩

end Kourovka1490.Gap

