import Kourovka1751.Chain
import Kourovka1751.IndexColors

noncomputable section
open Filter Topology Set Cardinal
namespace K1751
universe u

namespace Red
variable {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LinearOrder I] [OrderBot I] {B : Subgroup G} (R : Ranks G I B)

/-- Elements whose conjugates by sufficiently small elements are bounded in rank. -/
def tame : Subgroup G where
  carrier := {t | ∃ a : I, ∀ᶠ v in 𝓝 (1 : G), R.r (v⁻¹ * t * v) ≤ a}
  one_mem' := ⟨⊥, .of_forall fun v => by simp [NF.one R]⟩
  mul_mem' := by
    rintro t s ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b, ?_⟩
    filter_upwards [ha,hb] with v ht hs
    rw [show v⁻¹ * (t * s) * v = (v⁻¹ * t * v) * (v⁻¹ * s * v) by group]
    exact (R.mul _ _).trans (max_le_max ht hs)
  inv_mem' := by
    rintro t ⟨a,ha⟩
    refine ⟨a, ?_⟩
    filter_upwards [ha] with v ht
    rw [show v⁻¹ * t⁻¹ * v = (v⁻¹ * t * v)⁻¹ by group, R.inv]
    exact ht

/-- A continuous variation of a high element stays above the specified cutoff.
The smallness axiom is used at the rank of the original element. -/
theorem stayHigh (f : G → G) (hf : Continuous f) {a : I} (ha : a < R.r (f 1)) :
    ∀ᶠ z in 𝓝 (1 : G), a < R.r (f z) := by
  have ht : Tendsto (fun z => (f z)⁻¹ * f 1) (𝓝 (1 : G)) (𝓝 (1 : G)) := by
    have hc : Continuous (fun z => (f z)⁻¹ * f 1) := hf.inv.mul continuous_const
    simpa using hc.tendsto (1 : G)
  filter_upwards [ht.eventually (R.small (R.r (f 1)))] with z hz
  apply lt_of_not_ge
  intro h
  have hb : (f z)⁻¹ * f 1 ∈ B := hz
    ((R.mul _ _).trans (max_le (by rw [R.inv]; exact h.trans ha.le) le_rfl))
  have he := R.mul (f z) ((f z)⁻¹ * f 1)
  rw [mul_inv_cancel_left, (R.base _).mpr hb, max_bot_right] at he
  exact (not_le_of_gt ha) (he.trans h)

theorem simultaneous {S : Set G} (hs : S.Finite)
    (ht : ∀ t ∈ S, t ∉ tame R) (a : I)
    {U : Set G} (hu : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ y ∈ U, ∀ t ∈ S, a < R.r (y⁻¹ * t * y) := by
  classical
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨1,h1,by simp⟩
  | @insert s S _ hS ih =>
    obtain ⟨x,hx,hold⟩ := ih (fun t h => ht t (Set.mem_insert_of_mem _ h))
    have hp : ∀ᶠ z in 𝓝 (1 : G), ∀ t ∈ S, a < R.r ((z * x)⁻¹ * t * (z * x)) := by
      apply (eventually_all_finite hS).mpr
      intro t h
      apply stayHigh R (fun z => (z * x)⁻¹ * t * (z * x)) (by fun_prop)
      simpa using hold t h
    have hv : ∀ᶠ z in 𝓝 (1 : G), z * x ∈ U := by
      have hc : Continuous (fun z : G => z * x) := by fun_prop
      exact (hc.tendsto 1).eventually (hu.mem_nhds (by simpa using hx))
    by_contra hbad
    apply ht s (Set.mem_insert _ _)
    refine ⟨max a (R.r x), ?_⟩
    filter_upwards [hp,hv] with z hz hzx
    apply le_of_not_gt
    intro hh
    have hlow : R.r x < R.r (z⁻¹ * s * z) := (le_max_right _ _).trans_lt hh
    apply hbad
    refine ⟨z * x, hzx, ?_⟩
    intro t h
    rcases Set.mem_insert_iff.mp h with heq | h
    · subst t
      rw [show (z * x)⁻¹ * s * (z * x) = x⁻¹ * (z⁻¹ * s * z) * x by group,
        highConj R _ _ hlow]
      exact (le_max_left _ _).trans_lt hh
    · exact hz t h

theorem indexBound {k : ℕ} (hb : Bound G k) : (tame R).FiniteIndex := by
  classical
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  rcases _root_.finite_or_infinite (G ⧸ tame R) with hfin | hinf
  · exact hfin
  let e := Infinite.natEmbedding (G ⧸ tame R)
  have hreps : ∀ i : Fin (k + 1), ∃ g : G, (g : G ⧸ tame R) = e i.val :=
    fun i => QuotientGroup.mk_surjective _
  choose g hg using hreps
  let S : Set G := (fun p : Fin (k+1) × Fin (k+1) => (g p.1)⁻¹ * g p.2) ''
    {p | p.1 ≠ p.2}
  have hs : S.Finite := (Set.toFinite _).image _
  have ht : ∀ t ∈ S, t ∉ tame R := by
    rintro _ ⟨⟨i,j⟩,hij,rfl⟩ h
    have he : (g i : G ⧸ tame R) = (g j : G ⧸ tame R) := QuotientGroup.eq.mpr h
    rw [hg,hg] at he
    exact hij (Fin.ext (e.injective he))
  choose c hc using pairColor R
  let C : G → Fin (k+1) → Fin (k+1) → Bool × Bool :=
    fun x i j => c (g j * (g i)⁻¹) x
  obtain ⟨O,ho,⟨w,hw⟩,hbound⟩ := hb C
  let x : Fin (k+1) → G := fun i => (g i)⁻¹ * w
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => R.r (x i))).bddAbove
  have hU : ∀ᶠ y in 𝓝 (1 : G), ∀ i, g i * y * x i ∈ O := by
    apply eventually_all.mpr
    intro i
    have hcont : Continuous (fun y => g i * y * x i) := by fun_prop
    exact (hcont.tendsto 1).eventually (ho.mem_nhds (by simpa [x] using hw))
  obtain ⟨U,hsub,hu,h1⟩ := mem_nhds_iff.mp hU
  obtain ⟨y,hy,hhigh⟩ := simultaneous R hs ht a hu h1
  exfalso
  apply hbound (fun i => g i * y * x i) (hsub hy)
  intro i j he
  by_contra hij
  let t := g j * (g i)⁻¹
  have hm : (g i)⁻¹ * g j ∈ S := ⟨(i,j),hij,rfl⟩
  have hd : a < R.r ((g i * y)⁻¹ * t * (g i * y)) := by
    rw [show (g i * y)⁻¹ * t * (g i * y) = y⁻¹ * ((g i)⁻¹ * g j) * y by
      unfold t
      group]
    exact hhigh _ hm
  have hxy : ∀ l, R.r (x l) < R.r ((g i * y)⁻¹ * t * (g i * y)) :=
    fun l => (ha (Set.mem_range_self l)).trans_lt hd
  have hne := hc t (g i * y) (x i) (x j) (hxy i) (hxy j)
  rw [show t * (g i * y) = g j * y by unfold t; group] at hne
  exact hne (congrFun (congrFun he i) j)

theorem subMoves : Moves (B.comap (tame R).subtype) := by
  let K := tame R
  intro t
  obtain ⟨a,ha⟩ : ∃ a, ∀ᶠ v in 𝓝 (1 : G), R.r (v⁻¹ * t.val * v) ≤ a :=
    t.property
  have he : ∀ᶠ v in 𝓝 (1 : G), t.val⁻¹ * (v⁻¹ * t.val * v) ∈ B := by
    have hcont : Continuous (fun v : G => t.val⁻¹ * (v⁻¹ * t.val * v)) := by fun_prop
    have ht : Tendsto (fun v : G => t.val⁻¹ * (v⁻¹ * t.val * v))
        (𝓝 (1 : G)) (𝓝 (1 : G)) := by simpa using hcont.tendsto (1 : G)
    filter_upwards [ha, ht.eventually (R.small (max (R.r t.val) a))] with v hv hs
    exact hs ((R.mul _ _).trans (max_le_max (R.inv _).le hv))
  have hsub : Tendsto ((↑) : K → G) (𝓝 (1 : K)) (𝓝 (1 : G)) :=
    continuous_subtype_val.tendsto (1 : K)
  filter_upwards [hsub.eventually he] with v hv
  exact ⟨t⁻¹ * (v⁻¹ * t * v), hv, by group⟩

end Red

theorem finiteReduction {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {k : ℕ} {B : Subgroup G}
    (hu : ℵ₀ < #G) (hb : Bound G k) (hc : (B : Set G).Countable) (hl : LocalBase B) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ ∃ D : Subgroup K,
      (D : Set K).Countable ∧ LocalBase D ∧ Moves D := by
  obtain ⟨I,il,ib,iw,⟨R⟩⟩ := rank_model hu hc hl
  let K := Red.tame R
  refine ⟨K, Red.indexBound R hb, B.comap K.subtype, ?_, ?_, Red.subMoves R⟩
  · exact hc.preimage (f := ((↑) : K → G)) Subtype.val_injective
  intro J hj
  have hs : #(J.map K.subtype) < #G := by
    change #((J.map K.subtype : Subgroup G) : Set G) < #G
    rw [Subgroup.coe_map]
    exact mk_image_le.trans_lt (hj.trans_le (mk_set_le (K : Set G)))
  have ht : Tendsto ((↑) : K → G) (𝓝 (1 : K)) (𝓝 (1 : G)) :=
    continuous_subtype_val.tendsto (1 : K)
  filter_upwards [ht.eventually (hl (J.map K.subtype) hs)] with v hv
  intro hm
  exact hv (Subgroup.mem_map_of_mem _ hm)

end K1751
