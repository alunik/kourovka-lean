import K55.SlopeShift
import K55.SlopeLocal
import K55.ResidueTwists

/-! Combining the two families of rounded weights and cancelling Laurent twists. -/

noncomputable section
set_option autoImplicit false
namespace K55

open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    {w u : SlopePlace K} {R : Subring K}

lemma logWeight.cancel (hθ : u.θ = w.θ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a*b = 1) : logWeight w.θ a + logWeight u.θ b = 0 := by
  rw [hθ,← logWeight_mul w.θ ha hb,h]
  simp [logWeight]

lemma opposite_orders (hθ : u.θ = w.θ)
    (hv : ∀ x : K, x ≠ 0 → ∃ z : ℤ, Real.log (w.v x) = w.θ * z)
    (hu : ∀ a ∈ R, a ≠ 0 → 1 ≤ w.v a * u.v a) :
    ∃ z : K → ℤ, ∀ a : K, a ≠ 0 ∧ a ∈ R ∧ a⁻¹ ∈ R →
      logWeight w.θ (w.v a) = z a ∧ logWeight u.θ (u.v a) = ((-z a : ℤ) : ℝ) := by
  have h (x : K) : ∃ n : ℤ, x ≠ 0 → logWeight w.θ (w.v x) = n := by
    by_cases hx : x = 0
    · exact ⟨0,fun h ↦ (h hx).elim⟩
    obtain ⟨n,hn⟩ := hv x hx
    exact ⟨n,fun _ ↦ by unfold logWeight; rw [hn,mul_div_cancel_left₀ _ w.neg.ne]⟩
  choose z hz using h
  refine ⟨z,?_⟩
  rintro a ⟨ha,hmem,hi⟩
  have hp := hu _ hi (inv_ne_zero ha)
  rw [map_inv₀,map_inv₀,← mul_inv] at hp
  have hm := le_antisymm ((one_le_inv₀ (mul_pos (w.v.pos ha) (u.v.pos ha))).mp hp)
    (hu _ hmem ha)
  have hc := logWeight.cancel hθ (w.v.pos ha) (u.v.pos ha) hm
  rw [hz a ha] at hc
  exact ⟨hz _ ha,by rw [Int.cast_neg]; linarith⟩

def pairedSlopes (x y : Fin d → Plane) (j : Bool × Fin d) := if j.1 then x j.2 else y j.2

variable {b : Basis (Fin d) K V} {P Q : V ≃+ V} {r s r' s' : ℝ}

lemma pairedSlopes_zero (hθ : u.θ = w.θ)
    (L : LocalSlopes w b P Q r s) (M : LocalSlopes u b P Q r' s')
    (hr : 0 < r) (hs : 0 < s) (hr' : 0 < r') (hs' : 0 < s')
    (h1 : r*r' = 1) (h2 : s*s' = 1) :
    ∑ i, pairedSlopes L.t M.t i = 0 := by
  have e1 := logWeight.cancel hθ hr hr' h1
  have e2 := logWeight.cancel hθ hs hs' h2
  rw [← L.fst,← M.fst] at e1
  rw [← L.snd,← M.snd] at e2
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [pairedSlopes,↓reduceIte,Bool.false_eq_true]
  apply Prod.ext
  · rw [Prod.fst_add,Prod.fst_sum,Prod.fst_sum,Prod.fst_zero]
    exact_mod_cast e1
  · rw [Prod.snd_add,Prod.snd_sum,Prod.snd_sum,Prod.snd_zero]
    exact_mod_cast e2

namespace ArrayData

variable {α β : K ≃+* K} {m : ℕ} {q : K} {c e : ℕ → K} {A : Set ℕ}
    (B : ArrayData R α β m q c e A V)

lemma paired_array (L : LocalSlopes w b B.P B.Q r s) (M : LocalSlopes u b B.P B.Q r' s')
    (hw2 : w.v 2 = 1) (hu2 : u.v 2 = 1) {n : ℕ} (hn : n ∈ A)
    (hc : c n ≠ 0) (he : e n ≠ 0) {i j : ℤ}
    (hi : logWeight w.θ (w.v (c n)) = i) (hj : logWeight w.θ (w.v (e n)) = j)
    (hi' : logWeight u.θ (u.v (c n)) = ((-i : ℤ) : ℝ))
    (hj' : logWeight u.θ (u.v (e n)) = ((-j : ℤ) : ℝ))
    (k : Bool × Fin d) :
    Nonempty (Grid.Array m (pairedSlopes L.t M.t k +
      signed (Grid.place k) ((i : ℚ),(j : ℚ))) (Grid.Xcol n) (Grid.Ycol n)) := by
  obtain ⟨l,k⟩ := k
  cases l with
  | true =>
    obtain ⟨W⟩ := L.weight k
    exact ⟨Grid.observed_array (B.global_shift W hn hw2 hc he hi hj) n (B.triangle n hn)⟩
  | false =>
    obtain ⟨W⟩ := M.weight k
    have X := Grid.observed_array (B.global_shift W hn hu2 hc he hi' hj') n (B.triangle n hn)
    change Nonempty (Grid.Array m (M.t k + -((i : ℚ),(j : ℚ))) _ _)
    rw [show -((i : ℚ),(j : ℚ)) = (((-i : ℤ) : ℚ),((-j : ℤ) : ℚ)) by simp]
    exact ⟨X⟩

lemma effective_zero [Nonempty (Fin d)] (hm : 0 < m) (hA : A.Infinite)
    (ht : Twists R α β c e A)
    (L : LocalSlopes w b B.P B.Q r s) (M : LocalSlopes u b B.P B.Q r' s')
    (hw2 : w.v 2 = 1) (hu2 : u.v 2 = 1) (hθ : u.θ = w.θ)
    (hv : ∀ x : K, x ≠ 0 → ∃ z : ℤ, Real.log (w.v x) = w.θ * z)
    (hu : ∀ a ∈ R, a ≠ 0 → 1 ≤ w.v a * u.v a)
    (hdet : ∑ i, pairedSlopes L.t M.t i = 0) :
    ∃ T ⊆ A, T.Infinite ∧ ∃ n₀ ∈ T,
      (∀ n ∈ T, w.v (c n) = w.v (c n₀) ∧ w.v (e n) = w.v (e n₀)) ∧
      GaugeConclusion w.v b B.P B.Q (c n₀) (e n₀) := by
  obtain ⟨z,hz⟩ := opposite_orders hθ hv hu
  let shift (n : ℕ) : Plane := (z (c n),z (e n))
  have harr (n : ℕ) (hn : n ∈ A) (i : Bool × Fin d) :
      Nonempty (Grid.Array m (pairedSlopes L.t M.t i + signed (Grid.place i) (shift n))
        (Grid.Xcol n) (Grid.Ycol n)) := by
    obtain ⟨hi,hi'⟩ := hz _ (ht.cunit n hn)
    obtain ⟨hj,hj'⟩ := hz _ (ht.eunit n hn)
    exact B.paired_array L M hw2 hu2 hn (ht.cunit n hn).1 (ht.eunit n hn).1 hi hj hi' hj' i
  obtain ⟨T,hT,hTi,n₀,hn₀,h⟩ := Grid.common_twist (m := m) (by exact_mod_cast hm)
    (pairedSlopes L.t M.t) hdet A hA shift harr
  have hn' := hT hn₀
  refine ⟨T,hT,hTi,n₀,hn₀,?_,L.pure _ _ (ht.cunit _ hn').1 (ht.eunit _ hn').1 ?_⟩

  · intro n hn
    have eq := (h n hn).1
    constructor
    · apply logWeight_inj w.neg (w.v.pos (ht.cunit _ (hT hn)).1) (w.v.pos (ht.cunit _ hn').1)
      rw [(hz _ (ht.cunit _ (hT hn))).1,(hz _ (ht.cunit _ hn')).1]
      have hz' : (z (c n) : ℚ) = z (c n₀) := congrArg Prod.fst eq
      exact_mod_cast hz'
    · apply logWeight_inj w.neg (w.v.pos (ht.eunit _ (hT hn)).1) (w.v.pos (ht.eunit _ hn').1)
      rw [(hz _ (ht.eunit _ (hT hn))).1,(hz _ (ht.eunit _ hn')).1]
      have hz' : (z (e n) : ℚ) = z (e n₀) := congrArg Prod.snd eq
      exact_mod_cast hz'
  · intro i
    have eq := (h n₀ hn₀).2 (true,i)
    have h1 : (L.t i).1 + (z (c n₀) : ℚ) = 0 := congrArg Prod.fst eq
    have h2 : (L.t i).2 + (z (e n₀) : ℚ) = 0 := congrArg Prod.snd eq
    rw [(hz _ (ht.cunit _ hn')).1,(hz _ (ht.eunit _ hn')).1]
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

end ArrayData
end K55
