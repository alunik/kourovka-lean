import K1252.PathApprox

/-!
Pointwise convergence on a dense ordered set passes to every word, including
inverse letters, even when the base point varies.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace K1252.Path

variable {D I ι : Type} [LinearOrder D]

structure Coordinates (D : Type) [LinearOrder D] where
  val : D → ℝ
  mono : StrictMono val
  between : ∀ x y : ℝ, x < y → ∃ p, x < val p ∧ val p < y

theorem Coordinates.forward (u : Coordinates D) {F : Filter I}
    {f : I → ℝ → ℝ} (hf : ∀ i, StrictMono (f i)) {a : D → D}
    (ha : StrictMono a) (hs : Function.Surjective a)
    (hc : ∀ x, Tendsto (fun i => f i (u.val x)) F (𝓝 (u.val (a x))))
    {p : I → ℝ} {x : D} (hp : Tendsto p F (𝓝 (u.val x))) :
    Tendsto (fun i => f i (p i)) F (𝓝 (u.val (a x))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨y,hy,h'⟩ := u.between _ _ hb
    obtain ⟨z,rfl⟩ := hs y
    have hz := u.mono (ha.lt_iff_lt.mp (u.mono.lt_iff_lt.mp h'))
    filter_upwards [(hc z).eventually (lt_mem_nhds hy), hp.eventually (lt_mem_nhds hz)]
      with i hi hi'
    exact lt_trans hi (hf i hi')
  · intro b hb
    obtain ⟨y,hy,h'⟩ := u.between _ _ hb
    obtain ⟨z,rfl⟩ := hs y
    have hz := u.mono (ha.lt_iff_lt.mp (u.mono.lt_iff_lt.mp hy))
    filter_upwards [(hc z).eventually (gt_mem_nhds h'),hp.eventually (gt_mem_nhds hz)]
      with i hi hi'
    exact lt_trans (hf i hi') hi

theorem Coordinates.backward (u : Coordinates D) {F : Filter I}
    {f g : I → ℝ → ℝ} (hf : ∀ i, StrictMono (f i)) (hg : ∀ i y, f i (g i y) = y)
    {a : D → D} (ha : StrictMono a)
    (hc : ∀ x, Tendsto (fun i => f i (u.val x)) F (𝓝 (u.val (a x))))
    {p : I → ℝ} {x : D} (hp : Tendsto p F (𝓝 (u.val (a x)))) :
    Tendsto (fun i => g i (p i)) F (𝓝 (u.val x)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨y,hy,h'⟩ := u.between _ _ hb
    have hz := u.mono (ha (u.mono.lt_iff_lt.mp h'))
    filter_upwards [(hc y).eventually_lt hp hz] with i hi
    refine hy.trans ((hf i).lt_iff_lt.mp ?_)
    rw [hg]
    exact hi
  · intro b hb
    obtain ⟨y,hy,h'⟩ := u.between _ _ hb
    have hz := u.mono (ha (u.mono.lt_iff_lt.mp hy))
    filter_upwards [hp.eventually_lt (hc y) hz] with i hi
    refine lt_trans ((hf i).lt_iff_lt.mp ?_) h'
    rw [hg]
    exact hi

structure ChainAction (ρ : FreeGroup ι → D → D) : Prop where
  one : ∀ x, ρ 1 x = x
  mul : ∀ g h x, ρ (g*h) x = ρ h (ρ g x)
  inc : ∀ g, StrictMono (ρ g)

theorem ChainAction.surj {ρ : FreeGroup ι → D → D} (h : ChainAction ρ)
    (g : FreeGroup ι) : Function.Surjective (ρ g) :=
  fun x => ⟨ρ g⁻¹ x,by rw [← h.mul,inv_mul_cancel,h.one]⟩

theorem Coordinates.words (u : Coordinates D) {F : Filter I} {A : I → Curve ι}
    {ρ : FreeGroup ι → D → D} (h : ChainAction ρ)
    (hc : ∀ i x, Tendsto (fun j => path (A j).ctrl 1 (FreeGroup.of i) (u.val x)) F
      (𝓝 (u.val (ρ (FreeGroup.of i) x))))
    (w : FreeGroup ι) {p : I → ℝ} {x : D} (hp : Tendsto p F (𝓝 (u.val x))) :
    Tendsto (fun j => path (A j).ctrl 1 w (p j)) F (𝓝 (u.val (ρ w x))) := by
  induction w using FreeGroup.induction_on generalizing x p with
  | one =>
    simp only [fun j => (path_action (A j).ctrl 1).one, h.one]
    exact hp
  | of i =>
    exact u.forward (fun j => (path_action (A j).ctrl 1).inc (FreeGroup.of i))
      (h.inc _) (h.surj _) (hc i) hp
  | inv_of i _ =>
    refine u.backward (fun j => (path_action (A j).ctrl 1).inc (FreeGroup.of i))
      (fun j y => ?_) (h.inc _) (hc i) ?_
    · rw [← (path_action (A j).ctrl 1).mul,inv_mul_cancel,(path_action (A j).ctrl 1).one]
    · rw [← h.mul, inv_mul_cancel,h.one]
      exact hp
  | mul a b ha hb =>
    simp only [fun j => (path_action (A j).ctrl 1).mul, h.mul]
    exact hb (ha hp)

def chainSign (ρ : FreeGroup ι → D → D) (x : D) (g : FreeGroup ι) :=
  decide (x < ρ g x)

theorem Coordinates.signs (u : Coordinates D) {F : Filter I} {A : I → Curve ι}
    {ρ : FreeGroup ι → D → D} (h : ChainAction ρ)
    (hc : ∀ i x, Tendsto (fun j => path (A j).ctrl 1 (FreeGroup.of i) (u.val x)) F
      (𝓝 (u.val (ρ (FreeGroup.of i) x))))
    {p : I → ℝ} {x : D} (hp : Tendsto p F (𝓝 (u.val x)))
    (hf : ∀ w, w ≠ 1 → ρ w x ≠ x) :
    Tendsto (fun j => signAt (path (A j).ctrl 1) (p j)) F (𝓝 (chainSign ρ x)) := by
  apply tendsto_pi_nhds.mpr
  intro w
  apply tendsto_nhds_of_eventually_eq
  by_cases hw : w = 1
  · exact Eventually.of_forall fun j => by
      simp [hw,signAt,chainSign,(path_action (A j).ctrl 1).one,h.one]
  have ht := u.words h hc w hp
  rcases lt_or_gt_of_ne (hf w hw) with he|he
  · filter_upwards [ht.eventually_lt hp (u.mono he)] with j hj
    simp [signAt, chainSign, he.not_gt, hj.not_gt]
  · filter_upwards [hp.eventually_lt ht (u.mono he)] with j hj
    simp [signAt, chainSign, he, hj]

end K1252.Path

