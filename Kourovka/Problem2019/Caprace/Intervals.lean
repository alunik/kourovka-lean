import Caprace.MarkedContext

/-!
# Interval estimates after the last repeated query

For a return test, split at the last query hitting an earlier marked
address. The event up to that query is already determined before the
remainder of the interval starts. The return estimate on that remainder
can therefore be multiplied by the bound for the earlier query.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Caprace.Spine.Context

variable {n R H N : ℕ} {σ : ℕ → Bool} (C : Context n R H σ)

private theorem stale_weaken {U : Word n H σ} {l m t : ℕ} {W : Forest n R}
    (h : C.stale U m t W) (hl : l ≤ m) : C.stale U l t W := by
  obtain ⟨i,a,e,b,s,ht,hs,hu,hi,hm,hst,he⟩ := h
  exact ⟨i,a,e,b,s,ht,hs,hu,hi,hl.trans hm,hst,he⟩

private theorem return_interval (hd : 401 ≤ n+1) (hr : C.RawReturn N) (hs : C.RawStale N)
    (U : Word n H σ) (hu : retRed C.z U) (hn : U.length ≤ N)
    (l k : ℕ) (hk : l+k ≤ C.limit) (P : Forest n R → Prop) (hp : Earlier (H+l) P) :
    uProb (fun W => P W ∧ C.model.event .ret U (l+k) W ∧ C.avoids U l k W) ≤
      uProb P * (Rates.G (n+1) N * Rates.ρ (n+1)^k) := by
  unfold Rates.G
  apply uProb_last_geom (fun t => C.stale U l (l+t)) k (uProb_nonneg P)
    (Rates.F_nonneg hd N) (Nat.cast_nonneg N) (inv_nonneg.mpr (Rates.q_pos hd).le)
    (Rates.inv_lt_ρ hd)
  · refine le_trans (uProb_mono ?_) (hr U hu hn l k hk P hp)
    rintro W ⟨⟨hP,he,ha⟩,hclean⟩
    refine ⟨hP,he,ha,?_⟩
    intro u hlo hhi
    have h := hclean (u-l) (by omega)
    rwa [show l+(u-l) = u by omega] at h
  · intro t ht
    let Q := fun W => P W ∧ C.avoids U l t W ∧ C.stale U l (l+t) W
    have hQ : Earlier (H+(l+t+1)) Q := by
      rintro W E ⟨hP,ha,hs'⟩ he
      exact ⟨hp W E hP (Forest.history_eq_of_le he (by omega)),
        C.avoids_past U l t W E ha (Forest.history_eq_of_le he (by omega)),
        C.stale_past U l (l+t) W E hs' (Forest.history_eq_of_le he (by omega))⟩
    have hlast := hr U hu hn (l+t+1) (k-1-t) (by omega) Q hQ
    have hfirst := hs U hn l t (by omega) P hp
    have ha : 0 ≤ Rates.F (n+1) N * Rates.ρ (n+1) ^ (k-1-t) :=
      mul_nonneg (Rates.F_nonneg hd N) (pow_nonneg (Rates.ρ_pos hd).le _)
    refine le_trans (uProb_mono ?_) (hlast.trans (mul_le_mul_of_nonneg_right hfirst ha))
    rintro W ⟨⟨hP,he,havoid⟩,hS,hlast'⟩
    refine ⟨⟨hP,fun u hlo hhi => havoid u hlo (by omega),hS⟩,?_,?_,?_⟩
    · rwa [show l+t+1+(k-1-t) = l+k by omega]
    · exact fun u hlo hhi => havoid u (by omega) (by omega)
    · intro u hlo hhi hu'
      have h := hlast' (u-l) (by omega) (by omega)
      rw [show l+(u-l) = u by omega] at h
      exact h (C.stale_weaken hu' (by omega))

private theorem cost_nonneg (hd : 401 ≤ n+1) (N k : ℕ) (b : Kind) :
    0 ≤ Model.price (n+1) N b * Model.rate (n+1) b ^ k := by
  by_cases hb : b = .ret
  · simp only [Model.price,Model.rate,ite_eq_left hb]
    exact mul_nonneg (Rates.G_nonneg hd N) (pow_nonneg (Rates.ρ_pos hd).le _)
  · simp only [Model.price,Model.rate,ite_eq_right hb,one_mul]
    exact pow_nonneg (inv_nonneg.mpr (Rates.q_pos hd).le) _

private theorem interval (hd : 401 ≤ n+1) (hr : C.RawReturn N) (hs : C.RawStale N)
    (ht : C.RawTarget) (b : Kind) (U : Word n H σ) (hu : C.model.allowed b U)
    (hn : U.length ≤ N) (l k : ℕ) (P : Forest n R → Prop) (hp : Earlier (H+l) P) :
    uProb (fun W => P W ∧ C.model.event b U (l+k) W ∧ C.avoids U l k W) ≤
      uProb P * (Model.price (n+1) N b * Model.rate (n+1) b ^ k) := by
  by_cases hlim : l+k ≤ C.limit
  · by_cases hb : b = .ret
    · subst b
      exact C.return_interval hd hr hs U hu hn l k hlim P hp
    · simp only [Model.price,Model.rate,ite_eq_right hb,one_mul]
      exact ht b hb U l k hlim P hp
  · have hno : ∀ W, ¬ C.model.event b U (l+k) W := fun _ h => hlim h.1.1
    have hz : uProb (fun W => P W ∧ C.model.event b U (l+k) W ∧ C.avoids U l k W) = 0 :=
      by simp [uProb,hno]
    rw [hz]
    exact mul_nonneg (uProb_nonneg P) (cost_nonneg hd N k b)

/-- Apply the interval estimate first with no conditioning, and then
conditioned on the last occurrence of the current marked address. -/
theorem intervals (hd : 401 ≤ n+1) (hr : C.RawReturn N) (hs : C.RawStale N)
    (ht : C.RawTarget) : C.model.Intervals (n+1) N := by
  constructor
  · intro b U hu hn k _
    have hh := C.interval hd hr hs ht b U hu hn 0 k (fun _ => True) (fun _ _ _ _ => trivial)
    refine le_trans (uProb_mono ?_) (hh.trans
      (mul_le_of_le_one_left (cost_nonneg hd N k b) (uProb_le_one _)))
    rintro W ⟨he,hclean⟩
    rw [zero_add]
    exact ⟨trivial,he,fun u _ hhi => hclean u (by omega)⟩
  · intro b U hu hn k _ t htk
    let P := fun W => C.model.event b U t W ∧ C.model.uses U t W
    have hp : Earlier (H+(t+1)) P := by
      rintro W E ⟨he,hu'⟩ ha
      have hh := Forest.history_eq_of_le ha (by omega : H+t ≤ H+(t+1))
      exact ⟨C.event_past b U t W E he hh,C.uses_past U t W E hu' hh⟩
    refine le_trans (uProb_mono ?_)
      (C.interval hd hr hs ht b U hu hn (t+1) (k-1-t) P hp)
    rintro W ⟨he,huse,hclean⟩
    refine ⟨⟨C.event_prev he htk.le,huse⟩,?_,?_⟩
    · rwa [show t+1+(k-1-t) = k by omega]
    · exact fun u hlo hhi => hclean u hlo (by omega)

end Caprace.Spine.Context
