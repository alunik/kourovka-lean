import K1252.PathMap
import K1252.PathBlend

/-! Simultaneous approximation of increasing generator maps on a countable chain. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace K1252.Path

variable {D ι : Type} [LinearOrder D]

theorem approximate_marked {u : D → ℝ} (hu : StrictMono u)
    {φ : D → D} (hφ : StrictMono φ) (s : Finset D) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ → ℝ, Controlled d ∧ ∀ x ∈ s, ‖u x + d (u x) - u (φ x)‖ < ε := by
  classical
  let f := Function.extend u (u ∘ φ) id
  have he (x : D) : f (u x) = u (φ x) := by
    simp [f,hu.injective.extend_apply]
  have hm : StrictMonoOn f ↑(s.image u) := by
    intro x hx y hy h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    rw [he,he]
    exact hu (hφ (hu.lt_iff_lt.mp h))
  obtain ⟨_,_,h⟩ := approximate_partial f (s.image u) hm
  obtain ⟨d,hd,_,ha⟩ := h ε hε
  exact ⟨d,hd,fun x hx => by simpa only [he] using ha (u x) (Finset.mem_image_of_mem u hx)⟩

variable [Fintype ι]

structure Curve (ι : Type) where
  d : ι → ℝ → ℝ
  ctrl : ∀ i, Controlled (d i)
  generic : Generic d

theorem approximate_generic (hn : 1 < Fintype.card ι) {u : D → ℝ} (hu : StrictMono u)
    {φ : ι → D → D} (hφ : ∀ i, StrictMono (φ i)) (s : Finset D) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Curve ι, ∀ i x, x ∈ s →
      ‖path A.ctrl 1 (FreeGroup.of i) (u x) - u (φ i x)‖ < ε := by
  classical
  have hhalf := half_pos hε
  choose d hd ha using fun i => approximate_marked hu (hφ i) s hhalf
  obtain ⟨f,hf,hc,he,_⟩ := exists_controlled_near hn hd hhalf
  refine ⟨⟨f,hc,hf⟩,?_⟩
  intro i x hx
  change ‖path hc 1 (FreeGroup.of i) (u x) - u (φ i x)‖ < ε
  rw [path_letter hc ⟨zero_le_one,le_rfl⟩,one_mul]
  have hh := norm_add_le (u x + d i (u x) - u (φ i x)) (f i (u x) - d i (u x))
  rw [show u x + d i (u x) - u (φ i x) + (f i (u x) - d i (u x)) =
    u x + f i (u x) - u (φ i x) by ring] at hh
  linarith [ha i x hx,he i (u x)]

abbrev Stage (D : Type) := Finset D × ℕ

theorem approximate_net (hn : 1 < Fintype.card ι) {u : D → ℝ} (hu : StrictMono u)
    {φ : ι → D → D} (hφ : ∀ i, StrictMono (φ i)) :
    ∃ A : Stage D → Curve ι, ∀ i x,
      Tendsto (fun j => path (A j).ctrl 1 (FreeGroup.of i) (u x)) atTop (𝓝 (u (φ i x))) := by
  classical
  choose A ha using fun j : Stage D =>
    approximate_generic hn hu hφ j.1 (ε := ((j.2 : ℝ)+1)⁻¹) (by positivity)
  refine ⟨A,fun i x => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt ε⁻¹
  filter_upwards [eventually_ge_atTop (({x},n) : Stage D)] with j hj
  rw [dist_eq_norm]
  apply (ha j i x (hj.1 (Finset.mem_singleton_self x))).trans
  have hn' : (n:ℝ) ≤ (j.2:ℝ) := by exact_mod_cast (show n ≤ j.2 from hj.2)
  exact (inv_lt_comm₀ (by positivity) hε).mpr (by linarith)

end K1252.Path

