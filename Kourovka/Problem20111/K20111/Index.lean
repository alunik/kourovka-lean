import K20111.Statement
import K20111.Symbols
import K20111.ActionShear

/-! Finite jets and passage from tails to arbitrary abstract finite-index subgroups. -/
noncomputable section
namespace K20111
open MvPowerSeries Blowup

theorem infiniteG : Infinite G := by
  apply Infinite.of_injective shear
  intro a b he
  have e := congrArg (fun g : G => g true) he
  simp only [shear_y, add_right_inj] at e
  have t := congrArg MvPowerSeries.order e
  rw [X_pow_eq, X_pow_eq, order_monomial_of_ne_zero (by exact one_ne_zero),
    order_monomial_of_ne_zero (by exact one_ne_zero), Finsupp.degree_single,
    Finsupp.degree_single, Nat.cast_inj] at t
  omega

def jetKer (d : ℕ) (hd : 2 ≤ d) : Subgroup G where
  carrier := {g | level d g}
  one_mem' := level.one d
  mul_mem' ha hb := level.mul ha hb hd
  inv_mem' ha := level.inv ha hd

theorem jet_normal (d : ℕ) (hd : 2 ≤ d) : (jetKer d hd).Normal :=
  ⟨fun _ ha g => level.conj ha g hd⟩

theorem jet_index (d : ℕ) (hd : 2 ≤ d) : (jetKer d hd).FiniteIndex := by
  classical
  let T := {j : Bool →₀ ℕ // j.degree < d}
  have : Finite T := (Finsupp.finite_of_degree_lt (σ := Bool) d).to_subtype
  let f : (G ⧸ jetKer d hd) → Bool → T → k := fun q i a => coeff a.val ((q.out⁻¹ : G) i)
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  refine Finite.of_injective f ?_
  intro x y h
  have t : level d (x.out⁻¹ * (y.out⁻¹)⁻¹) := by
    apply level_div_iff.mpr
    apply deep_coeff.mpr
    intro i a ha
    exact congrFun (congrFun h i) (⟨a,ha⟩ : T)
  rw [inv_inv] at t
  exact x.out_eq.symm.trans ((QuotientGroup.eq.mpr t).trans y.out_eq)

theorem residuallyFinite : RF G := by
  intro g hg
  by_contra h
  apply hg
  apply G.ext
  apply deep_all
  intro n
  have hn : 2 ≤ n+2 := by omega
  have hin : g ∈ jetKer (n+2) hn := by
    by_contra h'
    exact h ⟨_,jet_normal _ hn,jet_index _ hn,h'⟩
  exact level.mono (d := n+2) hin (by omega)

def OpenNormals : Prop := ∀ {N : Subgroup G} {m : ℕ}, 2 ≤ m → NormalIn N m → N ≠ ⊥ →
  ∃ d : ℕ, 2 ≤ d ∧ ∀ g, level d g → g ∈ N

theorem OpenNormals.all (h : OpenNormals) : tailOpen :=
  fun _ hn hne => h (m := 2) le_rfl (fun g _ a ha => hn.conj_mem a ha g) hne

theorem hereditary (h : OpenNormals) : HJI G := by
  refine ⟨infiniteG, ?_⟩
  intro H hH N hn hne
  have := infiniteG
  have hc : H.normalCore ≠ ⊥ := by
    intro he
    have hb : H.normalCore.FiniteIndex := inferInstance
    rw [he] at hb
    exact infiniteG.not_finite (Subgroup.finiteIndex_bot_iff.mp hb)
  obtain ⟨m,hm,hsub⟩ := h.all H.normalCore H.normalCore_normal hc
  have ht : NormalIn (N.map H.subtype) m := by
    intro g hg a ha
    let z : H := ⟨g,H.normalCore_le (hsub g hg)⟩
    obtain ⟨b,hb,rfl⟩ := Subgroup.mem_map.mp ha
    exact Subgroup.mem_map.mpr ⟨z*b*z⁻¹,hn.conj_mem b hb z,rfl⟩
  have hn' : N.map H.subtype ≠ ⊥ := by
    intro he
    apply hne
    apply le_bot_iff.mp
    intro a ha
    have t : H.subtype a ∈ N.map H.subtype := Subgroup.mem_map.mpr ⟨a,ha,rfl⟩
    rw [he, Subgroup.mem_bot] at t
    exact Subgroup.mem_bot.mpr (H.subtype_injective (t.trans (map_one H.subtype).symm))
  obtain ⟨d,hd,htail⟩ := h hm ht hn'
  have : (jetKer d hd).FiniteIndex := jet_index _ _
  have : (N.map H.subtype).FiniteIndex :=
    Subgroup.finiteIndex_of_le (show jetKer d hd ≤ N.map H.subtype from fun g hg => htail g hg)
  have : ((N.map H.subtype).comap H.subtype).FiniteIndex := inferInstance
  simpa only [Subgroup.comap_map_eq_self_of_injective H.subtype_injective] using this
end K20111
