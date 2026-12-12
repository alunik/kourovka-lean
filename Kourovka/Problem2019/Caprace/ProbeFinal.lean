import Caprace.RegularBound

/-! A moment bound for each reduced word, including overlapping subtrees. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Caprace.Probe

variable {n R k N : ℕ} {I : Type} {σ : ℕ → Bool}

def Windows (Q : Query I n R k σ) (u : List (Signed I)) (N : ℕ) : Prop :=
  ∀ {m t : ℕ}, t ≤ k → ∀ r : Fin m → Ray (width n σ) k,
    uProb (fun z : Forest n R × Ray (width n σ) k =>
      Q.before u r t z ∧ Q.returned u z.1 z.2 ∧ Q.Clear (t := t) u r z.1 z.2) ≤
      uProb (Q.before u r t) * (towerCoeff (Rates.θ (n+1)) N * Rates.β (n+1) ^ (k-t))

theorem step_of_windows (Q : Query I n R k σ) (u : List (Signed I))
    (hn : 401 ≤ n+1) (hl : u.length ≤ N) (hw : Windows Q u N)
    {m : ℕ} (hm : m < 64*N^2) (r : Fin m → Ray (width n σ) k) :
    ProbeStep (fun D => ∀ i, Q.returned u D (r i)) (Q.returned u) k (Q.stale u r)
      (towerCoeff (Rates.θ (n+1)) N) ((((64*N^2 : ℕ) : ℝ)+1) * (N : ℝ)^2)
      (Rates.q (n+1))⁻¹ (Rates.β (n+1)) := by
  have hp : 0 < n := by omega
  let _ : Nonempty (Ray (width n σ) k) :=
    ⟨fun i => ⟨0,by unfold width size; split <;> omega⟩⟩
  constructor
  · intro t ht D _
    refine (Q.stale_prob u r D ht hn).trans ?_
    have h₁ : (m : ℝ) ≤ ((64*N^2 : ℕ) : ℝ) := by exact_mod_cast hm.le
    have h₂ : (u.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hl
    have hq := Rates.q_pos hn
    gcongr
  · have hb := hw (Nat.zero_le k) r
    have he : Q.before u r 0 = fun z => ∀ j, Q.returned u z.1 (r j) := by
      funext z
      simp [Query.before]
    rw [he, uProb_first (fun D => ∀ j, Q.returned u D (r j)), Nat.sub_zero] at hb
    refine le_trans (uProb_mono ?_) hb
    rintro z ⟨⟨hp',hz⟩,hc⟩
    exact ⟨hp',hz,fun b _ hb' => hc b hb'⟩
  · intro t ht
    have hb := hw (show t+1 ≤ k from ht) r
    have he : Q.before u r (t+1) = fun z => (∀ j, Q.returned u z.1 (r j)) ∧
        Q.stale u r t z := by
      funext z
      simp [Query.before]
    rw [he,show k-(t+1) = k-1-t by omega] at hb
    refine le_trans (uProb_mono ?_) hb
    rintro z ⟨⟨hp',hz⟩,hst,hc⟩
    exact ⟨⟨hp',hst⟩,hz,fun b hb' hb'' => hc b hb' hb''⟩

theorem failure_of_windows (hn : 401 ≤ n+1)
    (hw : ∀ {I : Type} [Fintype I] {k N : ℕ} {σ : ℕ → Bool} (Q : Query I n R k σ)
      (u : List (Signed I)), Red u → u ≠ [] → u.length ≤ N → Windows Q u N) :
    QueryFailure n R := by
  intro I inst k N σ Q u hr hne hl
  unfold Rates.R
  apply uProb_probe_failure (Q.returned u) k (64*N^2) (by positivity)
    (lt_of_lt_of_le zero_lt_one (towerCoeff_ge_one (Rates.θ_pos hn) N))
    (by positivity) (inv_nonneg.mpr (Rates.q_pos hn).le) (Rates.inv_lt_β hn)
  intro j hj r
  exact ⟨Q.stale u r,step_of_windows Q u hn hl (hw Q u hr hne hl) hj r⟩

end Caprace.Probe
