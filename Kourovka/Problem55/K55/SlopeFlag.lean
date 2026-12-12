import K55.Slope
import K55.SlopeExtension
import K55.SlopeDet

/-! Passing to a maximal invariant subspace and a simple quotient. -/

noncomputable section
set_option autoImplicit false

namespace K55
open Function Module

section
variable {K E F V : Type*} [NormedField K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup V] [Module K V]

def SlopeOp.pre (P : SlopeOp K V) (S : Submodule K V) : Submodule K V where
  carrier := {x | P x ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    show P (x+y) ∈ S
    rw [P.add]
    exact S.add_mem hx hy
  smul_mem' := by
    intro a x hx
    show P (a • x) ∈ S
    rw [P.smul]
    exact S.smul_mem _ hx

lemma SlopeOp.inv_stable [FiniteDimensional K V] (P : SlopeOp K V) (S : Submodule K V)
    (h : ∀ v ∈ S, P v ∈ S) : ∀ v ∈ S, P.inv v ∈ S := by
  have wf : WellFounded ((· > ·) : Submodule K V → Submodule K V → Prop) := wellFounded_gt
  induction S using wf.induction with
  | h S ih =>
    have hle : S ≤ P.pre S := fun x hx ↦ h x hx
    rcases hle.eq_or_lt with heq|hlt
    · intro x hx
      rw [heq]
      show P (P.inv x) ∈ S
      rwa [P.apply_inv]
    · have hh := ih (P.pre S) hlt (fun x hx ↦ hle hx)
      intro x hx
      have hy : P.inv x ∈ P.pre S := by
        show P (P.inv x) ∈ S
        rwa [P.apply_inv]
      have hz : P (P.inv (P.inv x)) ∈ S := hh _ hy
      rwa [P.apply_inv] at hz

def SlopeOp.conj (P : SlopeOp K V) (e : E ≃ₗ[K] V) : SlopeOp K E where
  toAddEquiv := (e.toAddEquiv.trans P.toAddEquiv).trans e.symm.toAddEquiv
  σ := P.σ
  σ_norm := P.σ_norm
  smul a x := by
    change e.symm (P (e (a • x))) = P.σ a • e.symm (P (e x))
    rw [map_smul,P.smul,map_smul]

@[simp] lemma SlopeOp.conj_apply (P : SlopeOp K V) (e : E ≃ₗ[K] V) (x : E) :
    P.conj e x = e.symm (P (e x)) := rfl

namespace SlopeOp

variable (P : SlopeOp K (E × F)) (hp : ∀ x, (P (x,0)).2 = 0)
    (hp' : ∀ x, (P.inv (x,0)).2 = 0)

include hp in
lemma fst_zero (x : E) : ((P (x,0)).1, (0 : F)) = P (x,0) :=
  Prod.ext rfl (hp x).symm

include hp in
lemma snd_right (x : E) (y : F) : (P (x,y)).2 = (P (0,y)).2 := by
  have h := congrArg Prod.snd (P.add (x,0) (0,y))
  simpa [hp] using h

def block (hp : ∀ x, (P (x,0)).2 = 0) (hp' : ∀ x, (P.inv (x,0)).2 = 0) : SlopeBlock K E F where
  left := {
    toAddEquiv := {
      toFun x := (P (x,0)).1
      invFun x := (P.inv (x,0)).1
      left_inv x := by dsimp only; rw [P.fst_zero hp,P.inv_apply]
      right_inv x := by dsimp only; rw [P.inv.fst_zero hp',P.apply_inv]
      map_add' x y := by simpa using congrArg Prod.fst (P.add (x,0) (y,0)) }
    σ := P.σ
    σ_norm := P.σ_norm
    smul a x := by
      change (P (a • x,0)).1 = P.σ a • (P (x,0)).1
      simpa using congrArg Prod.fst (P.smul a (x,0)) }
  right := {
    toAddEquiv := {
      toFun y := (P (0,y)).2
      invFun y := (P.inv (0,y)).2
      left_inv y := by
        dsimp only
        rw [← P.inv.snd_right hp' (P (0,y)).1]
        simp
      right_inv y := by
        dsimp only
        rw [← P.snd_right hp (P.inv (0,y)).1]
        simp
      map_add' x y := by simpa using congrArg Prod.snd (P.add (0,x) (0,y)) }
    σ := P.σ
    σ_norm := P.σ_norm
    smul a y := by
      change (P (0,a • y)).2 = P.σ a • (P (0,y)).2
      simpa using congrArg Prod.snd (P.smul a (0,y)) }
  err := {
    toFun y := (P (0,y)).1
    map_zero' := congrArg Prod.fst P.map_zero
    map_add' x y := by simpa using congrArg Prod.fst (P.add (0,x) (0,y)) }
  sig_eq := rfl
  err_smul a y := by
    change (P (0,a • y)).1 = P.σ a • (P (0,y)).1
    simpa using congrArg Prod.fst (P.smul a (0,y))

lemma block_act (z : E × F) : (P.block hp hp').act z = P z := by
  obtain ⟨x,y⟩ := z
  apply Prod.ext
  · change (P (x,0)).1 + (P (0,y)).1 = (P (x,y)).1
    simpa using congrArg Prod.fst (P.add (x,0) (0,y)).symm
  · exact (P.snd_right hp x y).symm

end SlopeOp

def SlopeBlock.Models (B : SlopeBlock K E F) (P : SlopeOp K V) (e : (E × F) ≃ₗ[K] V) :
    Prop := B.right.σ = P.σ ∧ ∀ z, B.act z = e.symm (P (e z))

lemma SlopeOp.exists_block [FiniteDimensional K V] (P : SlopeOp K V) (S T : Submodule K V)
    (hST : IsCompl S T) (hS : ∀ v ∈ S, P v ∈ S) :
    ∃ B : SlopeBlock K S T, B.Models P (S.prodEquivOfIsCompl T hST) := by
  let e := S.prodEquivOfIsCompl T hST
  have h : ∀ x : S, (P.conj e (x,0)).2 = 0 := by
    intro x
    rw [P.conj_apply]
    apply (S.prodEquivOfIsCompl_symm_apply_snd_eq_zero T hST).mpr
    exact hS _ (by simp [e])
  have h' : ∀ x : S, ((P.conj e).inv (x,0)).2 = 0 := by
    intro x
    change (e.symm (P.inv (e (x,0)))).2 = 0
    apply (S.prodEquivOfIsCompl_symm_apply_snd_eq_zero T hST).mpr
    exact P.inv_stable S hS _ (by simp [e])
  exact ⟨(P.conj e).block h h',rfl,(P.conj e).block_act h h'⟩

namespace SlopeBlock

variable {P Q : SlopeOp K V} {B D : SlopeBlock K E F} {e : (E × F) ≃ₗ[K] V}

lemma Models.action (hB : B.Models P e) (z : V) :
    e.symm (P z) = B.act (e.symm z) := by rw [hB.2,e.apply_symm_apply]

lemma Models.comm (hB : B.Models P e) (hD : D.Models Q e)
    {q : K} (h : ∀ z, P (Q z) = q • Q (P z)) : B.CommutesUpTo D q := by
  have h' (z : E × F) : B.act (D.act z) = q • D.act (B.act z) := by
    rw [hB.2,hD.2,e.apply_symm_apply,h,map_smul,hB.2,hD.2,e.apply_symm_apply]
  exact ⟨fun y ↦ congrArg Prod.snd (h' (0,y)),fun x y ↦ congrArg Prod.fst (h' (x,y))⟩

lemma CommutesUpTo.left {q : K} (h : B.CommutesUpTo D q) (x : E) :
    B.left (D.left x) = q • D.left (B.left x) := by
  simpa using h.2 x 0

lemma Models.det [FiniteDimensional K V] [FiniteDimensional K E] [FiniteDimensional K F]
    (hB : B.Models P e) : P.detNorm = B.left.detNorm * B.right.detNorm := by
  let b := Module.finBasis K E
  let c := Module.finBasis K F
  let d := (b.prod c).map e
  have he : P.matrix d = Matrix.fromBlocks (B.left.matrix b)
      (b.toMatrix (fun i ↦ B.err (c i))) 0 (B.right.matrix c) := by
    have h' : P.matrix d = (b.prod c).toMatrix (fun i ↦ B.act ((b.prod c) i)) := by
      unfold SlopeOp.matrix d
      rw [Basis.toMatrix_map]
      apply congrArg _
      funext i
      exact (hB.2 ((b.prod c) i)).symm
    rw [h']
    ext i j
    cases i <;> cases j <;>
      simp [Basis.toMatrix_apply,Basis.prod_repr_inl,Basis.prod_repr_inr,
        act,
        SlopeOp.matrix_apply]
  rw [P.detNorm_eq d, he, Matrix.det_fromBlocks_zero₂₁, norm_mul]
  rfl

end SlopeBlock

def SlopeStableProper (P Q : SlopeOp K V) (S : Submodule K V) : Prop :=
  S ≠ ⊤ ∧ (∀ x ∈ S, P x ∈ S) ∧ ∀ x ∈ S, Q x ∈ S

lemma SlopeBlock.Models.simple {P Q : SlopeOp K V} {S T : Submodule K V} {hST : IsCompl S T}
    {B D : SlopeBlock K S T}
    (hB : B.Models P (S.prodEquivOfIsCompl T hST))
    (hD : D.Models Q (S.prodEquivOfIsCompl T hST))
    (hS : Maximal (SlopeStableProper P Q) S) : SlopeSimple B.right D.right := by
  let e := S.prodEquivOfIsCompl T hST
  let π : V →ₗ[K] T := (LinearMap.snd K S T).comp e.symm.toLinearMap
  have hs (y : T) : π (e (0,y)) = y := by
    change (e.symm (e (0,y))).2 = y
    rw [e.symm_apply_apply]
  have hz (x : V) : π x = 0 ↔ x ∈ S :=
    S.prodEquivOfIsCompl_symm_apply_snd_eq_zero T hST
  intro U h1 h2
  by_cases hu : U = ⊤
  · exact Or.inr hu
  left
  let R := U.comap π
  have hR : SlopeStableProper P Q R := by
    refine ⟨fun h ↦ hu ?_,?_,?_⟩
    · apply top_unique
      intro y _
      have hy : π (e (0,y)) ∈ U := show e (0,y) ∈ R from by rw [h]; trivial
      rwa [hs] at hy
    · intro x hx
      change (e.symm (P x)).2 ∈ U
      rw [hB.action]
      exact h1 _ hx
    · intro x hx
      change (e.symm (Q x)).2 ∈ U
      rw [hD.action]
      exact h2 _ hx
  have hle : S ≤ R := by
    intro x hx
    show π x ∈ U
    rw [(hz x).mpr hx]
    exact U.zero_mem
  have hle' : R ≤ S := hS.2 hR hle
  apply bot_unique
  intro y hy
  have h : e (0,y) ∈ R := by show π (e (0,y)) ∈ U; rwa [hs]
  exact (Submodule.mem_bot K).mpr ((hs y).symm.trans ((hz _).mpr (hle' h)))

end
end K55
