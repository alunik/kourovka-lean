import K1252.OrbitBound
import K1252.FiberOrders

/-! The two limiting right orders give opposite lift tests at every spanning tree. -/
set_option autoImplicit false
noncomputable section
namespace K1252.Path
open Set K1252.Fiber
variable {κ D : Type} [LinearOrder D] {L : ℕ} {P : PointTest κ}

theorem pointed_order (hl : LocalAt L P) (A : κ → Perm D) (ha : Regular A)
    (x : D) (hx : ¬P A x) :
    ∃ (_ : LinearOrder (FreeGroup κ)) (_ : MulRightMono (FreeGroup κ)),
      (fun w : FreeGroup κ => decide (1 < w)) ∈ failures L P := by
  letI := LinearOrder.lift' (walk A x) (ha x).1
  have hr : MulRightMono (FreeGroup κ) := by
    constructor
    intro g a b hab
    change walk A x (a*g) ≤ walk A x (b*g)
    rw [walk_mul, walk_mul, walk_le]
    exact hab
  refine ⟨inferInstance, hr, (mem_failures_iff hl A x ?_).mpr hx⟩
  intro w _
  rw [decide_eq_true_eq]
  change walk A x 1 < walk A x w ↔ _
  rw [walk_one]

theorem path_failure [Finite κ] {d : κ → ℝ → ℝ} (hd : ∀ i, Controlled (d i))
    (hg : Generic d) {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty)
    (hu : ∀ p ∈ U, signAt (path hd 1) p ∈ failures L P) :
    (failed (tagged (path hd)) (failures L P)).Nonempty := by
  have hs := path_dense hd hg 1 (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  obtain ⟨p,hp,hf⟩ := hs.inter_open_nonempty U ho hne
  exact ⟨((1,p),signAt (path hd 1) p),zero_lt_one,le_rfl,⟨hf,rfl⟩,hu p hp⟩

theorem boundary_of_collision (cross :
    ∀ {κ : Type} [Finite κ] [Nontrivial κ] {L : ℕ} {P : PointTest κ},
      LocalAt L P → PassTowers P →
      ∀ [LinearOrder (FreeGroup κ)] [MulRightMono (FreeGroup κ)],
        (fun w : FreeGroup κ => decide (1 < w)) ∈ failures L P → Collision P L) :
    Boundary := by
  intro κ _ _ L P _ hl hw B _ A ha x hx
  obtain ⟨o,r,hf⟩ := pointed_order hl A ha x hx
  obtain ⟨D,ord,Y,p,htrans,hn,hr,a,b,pa,pb,ra,rb,fa,gb,inv⟩ := cross hl hw hf
  refine ⟨D,ord,Y,p,htrans,hn,fun U => ⟨hr U,?_,?_⟩⟩
  · exact U.goodLift_of_shifts pb hl rb gb inv
  · exact U.badLift_of_failure pa hl ra fa

end K1252.Path
