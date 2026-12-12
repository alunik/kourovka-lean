import K55.SlopeFlag

/-! Every slope appearing in a composition series can be seen in a quotient. -/

noncomputable section
set_option autoImplicit false
namespace K55
universe u v

section
variable {K : Type v} [NormedField K] {V : Type u} [AddCommGroup V] [Module K V]

/-- An exact joint scale for a pair of generators. -/
def Scaled (P Q : SlopeOp K V) (t : ℝ × ℝ) : Prop :=
  ∃ p : SlopeGauge K V,
    (∀ x, p (P x) = t.1 * p x) ∧ ∀ x, p (Q x) = t.2 * p x

/-- A pair of scales occurring in a nonzero equivariant linear image. -/
def SlopeImage (P Q : SlopeOp K V) (q : K) (t : ℝ × ℝ) : Prop :=
  ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (R S : SlopeOp K W) (f : V →ₗ[K] W),
    R.σ = P.σ ∧ S.σ = Q.σ ∧ (∀ x, R (S x) = q • S (R x)) ∧
    (∃ x, f x ≠ 0) ∧ (∀ x, f (P x) = R (f x)) ∧
    (∀ x, f (Q x) = S (f x)) ∧ Scaled R S t

lemma Scaled.image [FiniteDimensional K V] [Nontrivial V]
    {P Q : SlopeOp K V} {t : ℝ × ℝ} {q : K}
    (ht : Scaled P Q t) (h : ∀ x, P (Q x) = q • Q (P x)) : SlopeImage P Q q t :=
  ⟨V,inferInstance,inferInstance,inferInstance,P,Q,LinearMap.id,rfl,rfl,h,exists_ne (0 : V),
    fun _ ↦ rfl,fun _ ↦ rfl,ht⟩

/-- The seminorm used before restricting the action to a simple dense rational space. -/
theorem SlopeImage.seminorm {P Q : SlopeOp K V} {t : ℝ × ℝ} {q : K}
    (ht : SlopeImage P Q q t) :
    ∃ p : V → ℝ, (∀ x, 0 ≤ p x) ∧ p 0 = 0 ∧ (∃ x, 0 < p x) ∧
      (∀ x y, p (x+y) ≤ max (p x) (p y)) ∧ (∀ (a : K) x, p (a • x) = ‖a‖ * p x) ∧
      (∀ x, p (P x) = t.1 * p x) ∧ ∀ x, p (Q x) = t.2 * p x := by
  obtain ⟨W,_,_,_,R,S,f,_,_,_,⟨x,hx⟩,h1,h2,p,hp,hq⟩ := ht
  exact ⟨fun y ↦ p (f y),fun y ↦ p.nonneg _,by simp,⟨x,p.pos hx⟩,
    fun y z ↦ by dsimp only; rw [map_add]; exact p.add_le _ _,
    fun a y ↦ by dsimp only; rw [map_smul,p.smul],fun y ↦ by dsimp only; rw [h1,hp],fun y ↦ by dsimp only; rw [h2,hq]⟩

end

namespace SlopeBlock
section
variable {K : Type v} [NormedField K] {E F V W : Type u}
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {P Q : SlopeOp K V} {B D : SlopeBlock K E F} {e : (E × F) ≃ₗ[K] V}

lemma Models.quotient [FiniteDimensional K F] [Nontrivial F] {q : K} {t : ℝ × ℝ}
    (hB : B.Models P e) (hD : D.Models Q e) (hc : B.CommutesUpTo D q)
    (ht : Scaled B.right D.right t) : SlopeImage P Q q t := by
  let f := (LinearMap.snd K E F).comp e.symm.toLinearMap
  refine ⟨F,inferInstance,inferInstance,inferInstance,B.right,D.right,f,hB.1,hD.1,hc.1,?_,?_,?_,ht⟩
  · obtain ⟨y,hy⟩ := exists_ne (0 : F)
    exact ⟨e (0,y),by simpa [f] using hy⟩
  · intro x
    change (e.symm (P x)).2 = _
    rw [hB.action]
    rfl
  · intro x
    change (e.symm (Q x)).2 = _
    rw [hD.action]
    rfl

def push (B : SlopeBlock K E F) (R : SlopeOp K W) (f : E →ₗ[K] W)
    (h : R.σ = B.left.σ) : SlopeBlock K W F where
  left := R
  right := B.right
  err := f.toAddMonoidHom.comp B.err
  sig_eq := h.trans B.sig_eq
  err_smul a y := by
    change f (B.err (a • y)) = B.right.σ a • f (B.err y)
    rw [B.err_smul,map_smul]

lemma CommutesUpTo.push {q : K} (hc : B.CommutesUpTo D q)
    {R S : SlopeOp K W} (f : E →ₗ[K] W) (hR : R.σ = B.left.σ) (hS : S.σ = D.left.σ)
    (h : ∀ x, R (S x) = q • S (R x))
    (h1 : ∀ x, f (B.left x) = R (f x)) (h2 : ∀ x, f (D.left x) = S (f x)) :
    (B.push R f hR).CommutesUpTo (D.push S f hS) q := by
  refine ⟨hc.1,?_⟩
  intro x y
  have he := congrArg f (hc.2 0 y)
  simp only [SlopeOp.map_zero,zero_add,map_add,map_smul,h1,h2] at he
  change R (S x + f (D.err y)) + f (B.err (D.right y)) =
    q • (S (R x + f (B.err y)) + f (D.err (B.right y)))
  rw [R.add,S.add,h,add_assoc,add_assoc,he,smul_add q (S (R x))]

lemma extend_map {R : SlopeOp K W} (hB : B.Models P e) {f : E →ₗ[K] W}
    (h : ∀ x, f (B.left x) = R (f x)) {M : F →ₗ[K] W}
    (hM : ∀ y, R (M y) + f (B.err y) = M (B.right y)) (x : V) :
    f (e.symm (P x)).1 - M (e.symm (P x)).2 = R (f (e.symm x).1 - M (e.symm x).2) := by
  rw [hB.action, R.sub]
  change f (B.left (e.symm x).1 + B.err (e.symm x).2) - M (B.right (e.symm x).2) = _
  rw [map_add,h,← hM,add_sub_add_right_eq_sub]

end

section
variable {K : Type v} [NontriviallyNormedField K] [CompleteSpace K]
    {E F V : Type u}
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] [AddCommGroup V] [Module K V]
    {P Q : SlopeOp K V} {B D : SlopeBlock K E F} {e : (E × F) ≃ₗ[K] V}

lemma Models.lift {q : K} {t u : ℝ × ℝ}
    (hB : B.Models P e) (hD : D.Models Q e) (hc : B.CommutesUpTo D q)
    (ht : SlopeImage B.left D.left q t) (hu : Scaled B.right D.right u)
    (ht₁ : 0 < t.1) (ht₂ : 0 < t.2) (hu₁ : 0 < u.1) (hu₂ : 0 < u.2)
    (hne : t ≠ u) : SlopeImage P Q q t := by
  obtain ⟨W,g,m,fd,R,S,f,hR,hS,h,⟨x,hx⟩,h1,h2,p,hp,hq⟩ := ht
  obtain ⟨p',hp',hq'⟩ := hu
  have hh : t.1 ≠ u.1 ∨ t.2 ≠ u.2 := by
    by_contra! he
    exact hne (Prod.ext he.1 he.2)
  obtain ⟨M,hM,hN⟩ := (B.push R f hR).split (D.push S f hS) (hc.push f hR hS h h1 h2)
    p p' ht₁ ht₂ hu₁ hu₂ hh hp hp' hq hq'
  let f' : V →ₗ[K] W :=
    (f.comp (LinearMap.fst K E F) - M.comp (LinearMap.snd K E F)).comp e.symm.toLinearMap
  refine ⟨W,g,m,fd,R,S,f',hR.trans (B.sig_eq.trans hB.1),hS.trans (D.sig_eq.trans hD.1),
    h,⟨e (x,0),?_⟩,extend_map hB h1 (M := M) hM,extend_map hD h2 (M := M) hN,p,hp,hq⟩
  simpa [f'] using hx

lemma Models.equal_scales {t : ℝ × ℝ}
    (hB : B.Models P e) (hD : D.Models Q e) (ht₁ : 0 < t.1) (ht₂ : 0 < t.2)
    (hl : Scaled B.left D.left t) (hr : Scaled B.right D.right t) : Scaled P Q t := by
  obtain ⟨p,hp,hq⟩ := hl
  obtain ⟨p',hp',hq'⟩ := hr
  obtain ⟨p'',hr,hs⟩ := B.equal_scales D p p' ht₁ ht₂ hp hp' hq hq'
  refine ⟨p''.pull e.symm,?_,?_⟩
  · intro x
    change p'' (e.symm (P x)) = t.1 * p'' (e.symm x)
    rw [hB.action,hr]
  · intro x
    change p'' (e.symm (Q x)) = t.2 * p'' (e.symm x)
    rw [hD.action,hs]

end
end SlopeBlock
end K55
