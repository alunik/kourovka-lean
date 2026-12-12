import K55.TowerInduction

/-! Converting the chosen characteristic-zero factor to the first stage
of Laurent descent. -/
noncomputable section
set_option autoImplicit false
namespace K55.Factor
open Module Laurent
variable {B K V : Type} [CommGroup B] [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (D : Factor B K V)

omit [CharZero K] [FiniteDimensional K V] in
lemma fraction_ring (S : Subring K) (hQ : ∀ a : ℚ, (a : K) ∈ S)
    (hB : ∀ b, (D.j b).val ∈ S) : IsFractionRing S K := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,ha,b,hb,_,e⟩ := D.frac S hQ hB z
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,e⟩

theorem bad (m : ℕ) (hm : 0 < m) (x y z : D.L)
    (hx : x.val = Γ.X^m) (hy : y.val = Γ.Y^m) (hz : z.val = Γ.Z^(m*m))
    (F : Subfield K) (hF : ∀ a, a ∈ F ↔ D.σ z a = a)
    (τ : Bool → RingAut F)
    (ht : ∀ a : F, (τ false a).val = D.σ x a)
    (hu : ∀ a : F, (τ true a).val = D.σ y a)
    (hcom : ∀ a, τ true (τ false a) = τ false (τ true a))
    (S : Subring K) (R : Subring F) (H : Tower τ ⊤ R)
    (hQ : ∀ a : ℚ, (a : K) ∈ S) (hB : ∀ b, (D.j b).val ∈ S)
    (hc : ∀ a : K, a ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∀ x : F, a * (x:K) ∈ S → c * x ∈ R) :
    Bad R (τ false) (τ true) := by
  have := H.noetherian
  have := D.fraction_ring S hQ hB
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range D.f)
  rw [D.spans,finrank_top] at h
  obtain ⟨w,hw,hw',hi⟩ := h
  let b := Basis.mk hi hw'.ge
  have hb : ∀ i, b i ∈ Set.range D.f := fun i => by simpa [b] using hw i
  have hC (a : A) : D.op z (D.f a) = (2:K)^(m*m) • D.f a := by
    rw [D.equiv,hz,central_image (K := K)]
  have hfix := coord_fixed b D.f F hF (D.op z) (D.semi z) (2^(m*m)) (pow_ne_zero _ (two_ne_zero : (2 : K) ≠ 0)) hC hb
  have hv := finiteW b D.f F hfix
  have hfg := fixed_lattice b D.f F hfix S R (D.small S hQ hB) hc
  obtain ⟨P,hP,hx'⟩ := opW F D.f (D.σ x) (τ false) ht x.val (D.op x) (D.semi x) (D.equiv x)
  obtain ⟨Q,hQ',hy'⟩ := opW F D.f (D.σ y) (τ true) hu y.val (D.op y) (D.semi y) (D.equiv y)
  rw [hx] at hx'
  rw [hy] at hy'
  let f := projectW F D.f
  have hA : Set.Infinite {n : ℕ | f (v n) ≠ 0} :=
    by
      apply Set.Infinite.mono _ D.survives
      exact fun n (hn : D.f (v n) ≠ 0) he => hn (congrArg Subtype.val he)
  refine ⟨hcom,m,hm,_,hA,fun _ => 1,fun _ => 1,?_,W F D.f,inferInstance,
    inferInstance,hv,⟨first_array f R P Q _ _ m (spansW _ _) hfg hP hQ'
      (H.ring_stable false) (H.ring_stable true) hcom hx' hy'⟩⟩
  exact ⟨by simp,by simp,by simp⟩

end K55.Factor



