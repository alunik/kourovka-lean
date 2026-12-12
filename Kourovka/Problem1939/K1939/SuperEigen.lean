import K1939.Defs

set_option autoImplicit false
open scoped commutatorElement
open Subgroup
namespace K1939.SuperAux
variable {G : Type} [Group G]

/-- A vector whose conjugates are powers of it spans a normal cyclic group. -/
theorem normal_line {u : G}
    (hu : ∀ g : G, ∃ k : ℕ, MulAut.conj g u = u ^ k) :
    (zpowers u).Normal := by
  constructor
  intro v hv g
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hv
  obtain ⟨m, hm⟩ := hu g
  change MulAut.conj g (u ^ k) ∈ zpowers u
  rw [map_zpow, hm]
  exact (zpowers u).zpow_mem ((zpowers u).pow_mem (mem_zpowers _) _) _

private lemma inv_four {u : G} (hu : u ^ 5 = 1) : u⁻¹ = u ^ 4 := by
  rw [inv_eq_iff_mul_eq_one]
  exact (pow_succ' u 4).symm.trans hu

/-- Elementary eigenvector step for one operator, preserving the previous eigenconditions.
The two factors of X² + 1 are X - 2 and X + 2 over the field of five elements. -/
private theorem eigen_step (x : G) (P : G → Prop)
    (hprod : ∀ v, P v → ∀ y : G, ∀ k : ℕ, P (MulAut.conj y v * v ^ k))
    (hexp : ∀ v, P v → v ^ 5 = 1)
    (hcom : ∀ v, P v → ∀ g : G, Commute (MulAut.conj g v) v)
    (hfour : ∀ v, P v → MulAut.conj (x ^ 4) v = v)
    {u : G} (hu : P u) (hune : u ≠ 1) :
    ∃ v, P v ∧ v ≠ 1 ∧ ∃ k : ℕ, MulAut.conj x v = v ^ k := by
  have hsq (v : G) :
      MulAut.conj x (MulAut.conj x v) = MulAut.conj (x ^ 2) v := by
    rw [sq, map_mul, MulAut.mul_apply]
  have hsplit : ∃ v, P v ∧ v ≠ 1 ∧
      (MulAut.conj (x ^ 2) v = v ∨ MulAut.conj (x ^ 2) v = v⁻¹) := by
    by_cases hz : MulAut.conj (x ^ 2) u * u = 1
    · exact ⟨u, hu, hune, Or.inr (eq_inv_of_mul_eq_one_left hz)⟩
    refine ⟨_, by simpa only [pow_one] using hprod u hu (x ^ 2) 1, hz, Or.inl ?_⟩
    have h2 : MulAut.conj (x ^ 2) (MulAut.conj (x ^ 2) u) = u := by
      rw [← MulAut.mul_apply, ← map_mul, ← sq, ← pow_mul]
      exact hfour u hu
    have hc := hcom u hu (x ^ 2)
    rw [map_mul, h2, hc.eq]
  obtain ⟨v, hv, hvne, hs | hs⟩ := hsplit
  · by_cases hz : MulAut.conj x v * v = 1
    · exact ⟨v, hv, hvne, 4, (eq_inv_of_mul_eq_one_left hz).trans (inv_four (hexp v hv))⟩
    refine ⟨_, by simpa only [pow_one] using hprod v hv x 1, hz, 1, ?_⟩
    rw [map_mul, hsq, hs, pow_one, (hcom v hv x).eq]
  · by_cases hz : MulAut.conj x v * v ^ 2 = 1
    · refine ⟨v, hv, hvne, 3, ?_⟩
      rw [← mul_right_cancel_iff (a := v ^ 2), hz, ← pow_add]
      exact (hexp v hv).symm
    refine ⟨_, hprod v hv x 2, hz, 2, ?_⟩
    rw [map_mul, hsq, hs, map_pow, ((hcom v hv x).pow_right 2).mul_pow,
      ← pow_mul, inv_four (hexp v hv)]
    exact (((hcom v hv x).pow_left 2).pow_right 4).eq.symm

theorem eigen_line [Finite G] (V : Subgroup G) [hV : V.Normal]
    (hc : ∀ u ∈ V, ∀ v ∈ V, Commute u v)
    (he : ∀ u ∈ V, u ^ 5 = 1)
    (h4 : ∀ x : G, ∀ u ∈ V, MulAut.conj (x ^ 4) u = u)
    (hab : ∀ x y : G, ∀ u ∈ V, MulAut.conj ⁅x, y⁆ u = u)
    (hne : V ≠ ⊥) :
    ∃ v ∈ V, v ≠ (1 : G) ∧ (zpowers v).Normal := by
  classical
  let := Fintype.ofFinite G
  have hm (x : G) {u : G} (hu : u ∈ V) : MulAut.conj x u ∈ V := hV.conj_mem u hu x
  have hxy (x y u : G) (hu : u ∈ V) :
      MulAut.conj x (MulAut.conj y u) = MulAut.conj y (MulAut.conj x u) := by
    have ht : ⁅x, y⁆ * (y * x) = x * y := by rw [commutatorElement_def]; group
    have hx := hab x y _ (hm (y * x) hu)
    rw [← MulAut.mul_apply, ← map_mul, ht, map_mul, map_mul, MulAut.mul_apply,
      MulAut.mul_apply] at hx
    exact hx
  have hall (s : Finset G) : ∃ u ∈ V, u ≠ (1 : G) ∧
      ∀ x ∈ s, ∃ k : ℕ, MulAut.conj x u = u ^ k := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨u, hu, hu'⟩ := V.bot_or_exists_ne_one.resolve_left hne
      exact ⟨u, hu, hu', by simp⟩
    | @insert x s _ ih =>
      obtain ⟨u, hu, hu', huS⟩ := ih
      let P := fun v : G => v ∈ V ∧ ∀ y ∈ s, ∃ k : ℕ, MulAut.conj y v = v ^ k
      have hprod : ∀ v, P v → ∀ y : G, ∀ k : ℕ, P (MulAut.conj y v * v ^ k) := by
        intro v hv y k
        refine ⟨V.mul_mem (hm y hv.1) (V.pow_mem hv.1 k), ?_⟩
        intro z hz
        obtain ⟨i, hi⟩ := hv.2 z hz
        refine ⟨i, ?_⟩
        rw [map_mul, hxy z y v hv.1, map_pow, hi, map_pow,
          ((hc _ (hm y hv.1) v hv.1).pow_right k).mul_pow, ← pow_mul, ← pow_mul,
          Nat.mul_comm i k]
      obtain ⟨v, hv, hvne, hvx⟩ := eigen_step x P hprod (fun v hv => he v hv.1)
        (fun v hv g => hc _ (hm g hv.1) v hv.1) (fun v hv => h4 x v hv.1)
        (u := u) ⟨hu, huS⟩ hu'
      refine ⟨v, hv.1, hvne, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hvx
      · exact hv.2 z hz
  obtain ⟨v, hv, hvne, hvall⟩ := hall Finset.univ
  exact ⟨v, hv, hvne, normal_line (fun x => hvall x (Finset.mem_univ _))⟩
end K1939.SuperAux
