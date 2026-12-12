import K1939.Defs
set_option autoImplicit false
open scoped commutatorElement
open Subgroup

namespace K1939
variable {G : Type} [Group G]

private lemma on_prime {M : Subgroup G} (hm : M.Normal) (h : (Nat.card M).Prime)
    (x y v : G) (hv : v ∈ M) : ⁅⁅x,y⁆,v⁆ = 1 := by
  let w := (y*x)⁻¹ * v * (y*x)
  have hw : w ∈ M := by simpa [w] using hm.conj_mem v hv (y*x)⁻¹
  have powers (g : G) : ∃ k : ℤ, g * w * g⁻¹ = w ^ k := by
    by_cases ht : w = 1
    · exact ⟨0, by simp [ht]⟩
    have : Fact (Nat.card M).Prime := ⟨h⟩
    have hn : (⟨w,hw⟩ : M) ≠ 1 := fun eq => ht (congrArg Subtype.val eq)
    have hz : (⟨g*w*g⁻¹, hm.conj_mem _ hw _⟩ : M) ∈ zpowers (⟨w,hw⟩ : M) :=
      mem_zpowers_of_prime_card rfl hn
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨k, by simpa using (congrArg M.subtype hk).symm⟩
  obtain ⟨i,hi⟩ := powers x
  obtain ⟨j,hj⟩ := powers y
  have e : x * (y * w * y⁻¹) * x⁻¹ = y * (x * w * x⁻¹) * y⁻¹ := by
    rw [hj, hi, ← conj_zpow, ← conj_zpow, hi, hj, ← zpow_mul, ← zpow_mul, mul_comm i j]
  rw [commutatorElement_def, commutatorElement_def]
  calc
    _ = (x * (y * w * y⁻¹) * x⁻¹) * v⁻¹ := by dsimp [w]; group
    _ = 1 := by rw [e]; dsimp [w]; group

theorem prime_action {M D : Subgroup G} (hm : M.Normal) (hd : D.Normal)
    (h : (D.relIndex M).Prime) (x y : G) : Fixes M D ⁅x,y⁆ := by
  let q := QuotientGroup.mk' D
  have hp : (Nat.card (M.map q)).Prime := by
    rw [← Subgroup.relIndex_ker, show q.ker = D from QuotientGroup.ker_mk' D]
    exact h
  intro v hv
  rw [← QuotientGroup.ker_mk' D, MonoidHom.mem_ker, map_commutatorElement,
    map_commutatorElement]
  exact on_prime (M := M.map q) (by dsimp [q]; infer_instance) hp (q x) (q y)
    _ (mem_map_of_mem q hv)
end K1939
