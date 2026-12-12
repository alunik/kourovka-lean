import ProdMin.FactorDefs
import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Minimality of the compact-by-discrete factors

For each competing topology, the compact cube is still embedded. Conjugation
on singleton indicators detects stabilizers. The tower's commutator condition
then forces the projection to the discrete quotient to be continuous.
-/

noncomputable section
namespace ProdMin.Tower

open Topology Filter SemidirectProduct

variable (D : Tower) (n : ℕ)

/-- A continuous commutator and the stabilizer tests force the projection
to be locally constant near the identity. -/
private theorem eventually_right_one {Y : Type} [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] (q : Y →* D.N n)
    (hz : IsClosed {x | q x = D.z n})
    (hfix : ∀ t : D.T n, ∀ᶠ x in 𝓝 (1 : Y), D.p n (q x) t = t) :
    ∀ᶠ x in 𝓝 (1 : Y), q x = 1 := by
  let V := {x : Y | q x = D.z n}ᶜ
  have hV : V ∈ 𝓝 (1 : Y) :=
    hz.isOpen_compl.mem_nhds (by simpa using (D.nz n).symm)
  let c : Y × Y → Y := fun u => u.1 * u.2 * (u.2 * u.1)⁻¹
  have hc : Continuous c :=
    (continuous_fst.mul continuous_snd).mul (continuous_snd.mul continuous_fst).inv
  have hU : c ⁻¹' V ∈ 𝓝 ((1 : Y), (1 : Y)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa [c] using hV)
  rw [nhds_prod_eq] at hU
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp hU
  let U := (s ∩ t) ∩ V
  have hu : U ∈ 𝓝 (1 : Y) := inter_mem (inter_mem hs ht) hV
  by_contra h
  have hB : ∀ v : D.T n, ∃ a ∈ q '' U, a ≠ 1 ∧ a ≠ D.z n ∧ D.p n a v = v := by
    intro v
    by_contra bad
    apply h
    filter_upwards [hu, hfix v] with x hx hfx
    by_contra hne
    exact bad ⟨q x, ⟨x, hx, rfl⟩, hne, hx.2, hfx⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, heq⟩ := D.detect n _ hB
  have hxy : c (x,y) ∈ V := hst (show (x,y) ∈ s ×ˢ t from ⟨hx.1.1, hy.1.2⟩)
  apply hxy
  change q (x * y * (y * x)⁻¹) = D.z n
  rw [map_mul, map_mul, map_inv, map_mul, mul_inv_eq_iff_eq_mul]
  exact heq

private theorem inl_act (x : D.G n) (f : D.K n) :
    (inl (D.act n x.right f) : D.G n) = x * inl f * x⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  apply SemidirectProduct.ext
  · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, mul_comm]
  · simp

private theorem cont_inl : Continuous (inl : D.K n → D.G n) :=
  (D.continuous_G_iff n).mpr ⟨continuous_id, continuous_const⟩

theorem minimal : Minimal (D.G n) := by
  intro s hs hsep hgroup
  have hi : Continuous[inferInstance, s] (inl : D.K n → D.G n) :=
    continuous_le_rng hs (D.cont_inl n)
  have he := hi.isClosedEmbedding inl_injective
  let q : D.G n →* D.N n := rightHom
  have hz : IsClosed {x : D.G n | q x = D.z n} := by
    have eq : {x : D.G n | q x = D.z n} =
        Set.range (fun f : D.K n => (inl f : D.G n) * inr (D.z n)) := by
      ext x
      constructor
      · intro hx
        change x.right = D.z n at hx
        exact ⟨x.left, by rw [← hx]; exact inl_left_mul_inr_right x⟩
      · rintro ⟨f, rfl⟩
        change ((inl f : D.G n) * inr (D.z n)).right = D.z n
        simp
    rw [eq]
    exact (isCompact_range (hi.mul continuous_const)).isClosed
  have hf (f : D.K n) : Continuous (fun x : D.G n => D.act n x.right f) := by
    apply he.isInducing.continuous_iff.mpr
    simp only [Function.comp_def, D.inl_act n]
    exact IsTopologicalGroup.continuous_conj' _
  have hfix (t : D.T n) : ∀ᶠ x in 𝓝 (1 : D.G n), D.p n (q x) t = t := by
    classical
    let f : D.K n := fun i => if i = t then Multiplicative.ofAdd 1 else 1
    have hc : Continuous (fun x : D.G n => D.act n x.right f t) :=
      (continuous_apply t).comp (hf f)
    have hev := hc.continuousAt (x := 1)
    rw [ContinuousAt, nhds_discrete Bit, tendsto_pure] at hev
    filter_upwards [hev] with x hx
    change D.act n x.right f t = D.act n (1 : D.G n).right f t at hx
    rw [one_right, map_one, MulAut.one_apply, act_apply] at hx
    have ht : (D.p n x.right).symm t = t := by
      by_contra h
      have hbit := congrArg Multiplicative.toAdd hx
      simp [f, h] at hbit
    change D.p n x.right t = t
    exact ((D.p n x.right).symm_apply_eq.mp ht).symm
  have hq : Continuous q := continuous_of_tendsto_nhds_one q
    (tendsto_nhds_of_eventually_eq (D.eventually_right_one n q hz hfix))
  have hr : Continuous (fun x : D.G n => (inr x.right : D.G n)) :=
    (continuous_of_discreteTopology (f := (inr : D.N n → D.G n))).comp hq
  have hl : Continuous (fun x : D.G n => x.left) := by
    apply he.isInducing.continuous_iff.mpr
    have eq : (inl : D.K n → D.G n) ∘ (fun x : D.G n => x.left) =
        (fun x : D.G n => x * (inr x.right)⁻¹) := by
      funext x
      exact eq_mul_inv_iff_mul_eq.mpr (inl_left_mul_inr_right x)
    rw [eq]
    exact continuous_id.mul hr.inv
  exact le_antisymm (continuous_id_iff_le.mp ((D.continuous_G_iff n (f := id)).mpr ⟨hl, hq⟩)) hs

end ProdMin.Tower
