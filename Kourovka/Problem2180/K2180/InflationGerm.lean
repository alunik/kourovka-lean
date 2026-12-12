import K2180.InflationStreams

/-! Left ordering the positive germ group by lexicographic comparisons
at a countable list of ultrafilters. -/
noncomputable section
namespace K2180.Inflation
open Filter Set Topology

variable {G : Type} [Group G]

structure PositiveFiber (ρ : Act G ℝ) (p : ℝ) where
  X : Type
  lin : LinearOrder X
  ct : Countable X
  dense : DenselyOrdered X
  inhabited : Nonempty X
  act : Act G X
  kernel : ∀ g : G, (ρ g =ᶠ[𝓝 p] id) → act g = 1
  rich : ∀ g : G, ¬ (ρ g =ᶠ[𝓝 p] id) → Rich (act g)
  sides : ∀ g : G, Flanked (act g)

attribute [instance] PositiveFiber.lin PositiveFiber.ct PositiveFiber.dense PositiveFiber.inhabited

namespace Positive
variable (ρ : Act G ℝ) (p : ℝ)
variable (hp : ∀ g : G, ρ g p = p)

def kernel : Subgroup G where
  carrier := {g | ρ g =ᶠ[𝓝 p] id}
  one_mem' := Eventually.of_forall fun _ => act_one ρ _
  mul_mem' {a b} ha hb := by
    change ρ a =ᶠ[𝓝 p] id at ha
    change ρ b =ᶠ[𝓝 p] id at hb
    change ρ (a*b) =ᶠ[𝓝 p] id
    filter_upwards [ha,hb] with x hx hy
    change ρ (a*b) x = x
    rw [act_mul,hy]
    exact hx
  inv_mem' {a} ha := by
    change ρ a =ᶠ[𝓝 p] id at ha
    change ρ a⁻¹ =ᶠ[𝓝 p] id
    filter_upwards [ha] with x hx
    change ρ a⁻¹ x = x
    calc
      _ = ρ a⁻¹ (ρ a x) := congrArg (ρ a⁻¹) hx.symm
      _ = x := by rw [← act_mul,inv_mul_cancel,act_one]

include hp in
theorem normal : (kernel ρ p).Normal := by
  constructor
  intro h hh g
  have he : ρ h =ᶠ[𝓝 p] id := hh
  have ht : Tendsto (ρ g⁻¹) (𝓝 p) (𝓝 p) := by
    simpa only [hp] using (ρ g⁻¹).continuous.tendsto p
  change ρ (g*h*g⁻¹) =ᶠ[𝓝 p] id
  filter_upwards [ht.eventually he] with x hx
  change ρ h (ρ g⁻¹ x) = ρ g⁻¹ x at hx
  change ρ (g*h*g⁻¹) x = x
  rw [act_mul, act_mul,hx,← act_mul,mul_inv_cancel,act_one]

theorem same {a b : G} :
    a⁻¹*b ∈ kernel ρ p ↔ ρ a =ᶠ[𝓝 p] ρ b := by
  change (ρ (a⁻¹*b) =ᶠ[𝓝 p] id) ↔ _
  constructor
  · intro h
    filter_upwards [h] with x hx
    calc
      ρ a x = ρ a (ρ (a⁻¹*b) x) := congrArg (ρ a) hx.symm
      _ = ρ b x := by rw [← act_mul,mul_inv_cancel_left]
  · intro h
    filter_upwards [h] with x hx
    change ρ (a⁻¹*b) x = x
    rw [act_mul,← hx,← act_mul,inv_mul_cancel,act_one]

theorem probe (a b : G) :
    ∃ u : Ultrafilter ℝ, (u : Filter ℝ) ≤ 𝓝 p ∧
      (ρ a =ᶠ[(u : Filter ℝ)] ρ b → ρ a =ᶠ[𝓝 p] ρ b) := by
  by_cases h : ρ a =ᶠ[𝓝 p] ρ b
  · obtain ⟨u,hu⟩ := Ultrafilter.exists_le (𝓝 p)
    exact ⟨u,hu,fun _ => h⟩
  · by_contra! bad
    apply h
    change {x | ρ a x = ρ b x} ∈ 𝓝 p
    rw [← le_principal_iff,le_iff_ultrafilter]
    intro u hu
    exact le_principal_iff.mpr (bad u hu).1

abbrev Vector (U : ℕ → Ultrafilter ℝ) := Lex ((i : ℕ) → Germ (U i : Filter ℝ) ℝ)

def compareAt (U : ℕ → Ultrafilter ℝ) (g : G) : Vector U :=
  toLex fun _ => Germ.ofFun (ρ g)

theorem compare_left (U : ℕ → Ultrafilter ℝ) (a b c : G)
    (h : compareAt ρ U a < compareAt ρ U b) :
    compareAt ρ U (c*a) < compareAt ρ U (c*b) := by
  obtain ⟨n,hn,lt⟩ := h
  refine ⟨n, fun i hi => ?_, ?_⟩
  · exact Germ.coe_eq.mpr ((Germ.coe_eq.mp (hn i hi)).mono
      (fun x hx => by rw [act_mul,act_mul,hx]))
  · exact Germ.coe_lt.mpr ((Germ.coe_lt.mp lt).mono
      (fun x hx => by rw [act_mul,act_mul]; exact (ρ c).strictMono hx))

variable [Countable G]

theorem separating : ∃ U : ℕ → Ultrafilter ℝ, ∀ a b : G,
    compareAt ρ U a = compareAt ρ U b ↔ ρ a =ᶠ[𝓝 p] ρ b := by
  obtain ⟨d,hd⟩ := exists_surjective_nat (G × G)
  choose U hU hD using fun n => probe ρ p (d n).1 (d n).2
  refine ⟨U,fun a b => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨n,hn⟩ := hd (a,b)
    have t := hD n
    rw [hn] at t
    exact t (Germ.coe_eq.mp (congrFun (congrArg ofLex h) n))
  · exact ofLex.injective (funext fun i => Germ.coe_eq.mpr (h.filter_mono (hU i)))

theorem left_order [N : (kernel ρ p).Normal] :
    ∃ _ : LinearOrder (G ⧸ kernel ρ p), MulLeftMono (G ⧸ kernel ρ p) := by
  obtain ⟨U,hU⟩ := separating ρ p
  let q := QuotientGroup.mk' (kernel ρ p)
  have onto : Function.Surjective q := QuotientGroup.mk_surjective
  choose s hs using (show Function.Surjective q from QuotientGroup.mk_surjective)
  have eq (a b : G) : q a = q b ↔ compareAt ρ U a = compareAt ρ U b := by
    rw [hU,← same]
    exact QuotientGroup.eq
  let f := fun y => compareAt ρ U (s y)
  have fi : Function.Injective f := by
    intro x y h
    exact (hs x).symm.trans (((eq _ _).mpr h).trans (hs y))
  have hfg (g : G) : f (q g) = compareAt ρ U g := (eq _ _).mp (hs _)
  letI := LinearOrder.lift' f fi
  refine ⟨inferInstance,⟨?_⟩⟩
  intro a b c h
  rcases h.eq_or_lt with he | hl
  · rw [he]
  obtain ⟨a,rfl⟩ := onto a
  obtain ⟨b,rfl⟩ := onto b
  obtain ⟨c,rfl⟩ := onto c
  change f (q b) < f (q c) at hl
  rw [hfg,hfg] at hl
  apply le_of_lt
  change f (q a * q b) < f (q a * q c)
  rw [← map_mul,← map_mul,hfg,hfg]
  exact compare_left ρ U _ _ _ hl

include hp in
theorem fiber : Nonempty (PositiveFiber ρ p) := by
  letI := normal ρ p hp
  obtain ⟨lin,ml⟩ := left_order ρ p
  letI := lin
  letI := ml
  let q := QuotientGroup.mk' (kernel ρ p)
  letI : Countable (G ⧸ kernel ρ p) := Function.Surjective.countable (f := q) QuotientGroup.mk_surjective
  let A := Cuts.alphabet (G ⧸ kernel ρ p)
  refine ⟨⟨A.Stream,inferInstance,A.stream_countable,A.dense,⟨A.const⟩,A.diag.comp q,
    fun g hg => ?_, fun g hg => A.rich _ ?_,fun g => A.flanked _⟩⟩
  · have he : q g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [MonoidHom.comp_apply, he, map_one]
  · exact fun h => hg ((QuotientGroup.eq_one_iff g).mp h)

end Positive
#print axioms Positive.fiber
end K2180.Inflation
