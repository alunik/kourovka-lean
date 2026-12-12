import K55.ArrayData
import K55.FixedLattice

/-! The first system has trivial twists. -/
noncomputable section
set_option autoImplicit false
namespace K55

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem central_image (f : A →+ V) (m : ℕ) (a : A) :
    f (act (Γ.Z^m) a) = (2 : K)^m • f a := by
  induction m with
  | zero => rw [pow_zero,pow_zero,act_one,one_smul]
  | succ m ih =>
    rw [pow_succ',act_mul,z_double,map_add,ih,pow_succ',mul_smul,two_smul]

theorem swap (m : ℕ) : Γ.Y^m * Γ.X^m = Γ.Z^(m*m) * (Γ.X^m * Γ.Y^m) := by
  have h := H.swap_zpow H.YX (H.Z_commute _) (H.Z_commute _) (m:ℤ) (m:ℤ)
  rw [← Nat.cast_mul, zpow_natCast, zpow_natCast, zpow_natCast, mul_assoc] at h
  simpa only [Γ.X,Γ.Y,Γ.Z,map_mul,map_pow] using congrArg Γ.ι h

theorem initial_comm {α β : RingAut K} (f : A →+ V) (P Q : V ≃+ V)
    (m : ℕ) (hspan : Submodule.span K (Set.range f) = ⊤)
    (hα : ∀ a x, P (a • x) = α a • P x) (hβ : ∀ a x, Q (a • x) = β a • Q x)
    (hc : ∀ a, β (α a) = α (β a))
    (he : ∀ a, P (f a) = f (act (Γ.X^m) a))
    (hd : ∀ a, Q (f a) = f (act (Γ.Y^m) a)) (x : V) :
    Q (P x) = (2 : K)^(m*m) • P (Q x) := by
  have hx : x ∈ Submodule.span K (Set.range f) := by rw [hspan]; trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    rw [he,hd,hd,he,← act_mul,← act_mul,swap,act_mul,central_image (K := K)]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,map_add,hu,hv,map_add,map_add,smul_add]
  | smul a u _ hu => rw [hα,hβ,hβ,hα,hc,hu,smul_comm]

theorem stable_span (f : A →+ V) (R : Subring K) (g : Γ) (P : V ≃+ V)
    (α : RingAut K) (hα : ∀ a x, P (a • x) = α a • P x)
    (hr : ∀ a, α a ∈ R ↔ a ∈ R) (he : ∀ a, P (f a) = f (act g a)) :
    ∀ x, P x ∈ Submodule.span R (Set.range f) ↔ x ∈ Submodule.span R (Set.range f) := by
  let U := Submodule.span R (Set.range f)
  have step (Q : V ≃+ V) (β : RingAut K) (hβ : ∀ a x, Q (a • x) = β a • Q x)
      (hb : ∀ a ∈ R, β a ∈ R) (k : Γ) (hd : ∀ a, Q (f a) = f (act k a))
      (x : V) (hx : x ∈ U) : Q x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,rfl⟩ := hz
      rw [hd]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => rw [map_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul r x _ hx =>
      rw [Subring.smul_def,hβ]
      exact U.smul_mem (⟨_,hb _ r.property⟩ : R) hx
  intro x
  refine ⟨fun h => ?_, step P α hα (fun a => (hr a).mpr) g he x⟩
  have j := step P.symm α.symm (by
    intro a y
    apply P.injective
    rw [P.apply_symm_apply,hα,α.apply_symm_apply,P.apply_symm_apply])
    (fun a ha => (hr _).mp (by rwa [α.apply_symm_apply])) g⁻¹ (by
      intro a
      apply P.injective
      rw [P.apply_symm_apply,he,← act_mul,mul_inv_cancel,act_one]) _ h
  rwa [P.symm_apply_apply] at j

def first_array (f : A →+ V) (R : Subring K) (P Q : V ≃+ V)
    (α β : RingAut K) (m : ℕ)
    (hspan : Submodule.span K (Set.range f) = ⊤)
    (hfg : (Submodule.span R (Set.range f)).FG)
    (hα : ∀ a x, P (a • x) = α a • P x) (hβ : ∀ a x, Q (a • x) = β a • Q x)
    (hr : ∀ a, α a ∈ R ↔ a ∈ R) (hs : ∀ a, β a ∈ R ↔ a ∈ R)
    (hc : ∀ a, β (α a) = α (β a))
    (he : ∀ a, P (f a) = f (act (Γ.X^m) a))
    (hd : ∀ a, Q (f a) = f (act (Γ.Y^m) a)) :
    ArrayData R α β m ((2 : K)^(m*m)) (fun _ => 1) (fun _ => 1)
      {n : ℕ | f (v n) ≠ 0} V where
  M := Submodule.span R (Set.range f)
  P := P
  Q := Q
  w n h := f (act (Γ.ι h) (v n))
  fg := hfg
  span := top_unique (hspan.ge.trans (Submodule.span_mono (Submodule.subset_span)))
  stableP := stable_span f R _ P α hα hr he
  stableQ := stable_span f R _ Q β hβ hs hd
  semiP := hα
  semiQ := hβ
  comm := initial_comm f P Q m hspan hα hβ hc he hd
  survives n hn := ⟨1,by rw [map_one,act_one]; exact hn⟩
  xeq n _ h := by rw [one_smul,he,← act_mul,map_mul,map_pow]; rfl
  yeq n _ h := by rw [one_smul,hd,← act_mul,map_mul,map_pow]; rfl
  zeq n _ h := by
    rw [map_mul,act_mul]
    change f (act Γ.Z _) = _
    rw [z_double,map_add,two_smul]
  triangle n _ h := map_act_v_rel f n h

end K55


