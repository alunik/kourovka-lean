import K20111.Slots

noncomputable section
open MvPowerSeries
namespace K20111
open Slots

private theorem channel {N : Subgroup G} {m d r : ℕ} {g : G} {v : V} {F : R}
    (hm : 2 ≤ m) (hn : NormalIn N m) (hd : 2 ≤ d) (hg : g ∈ N)
    (hp : symbol d g v) (i j : Bool) (hr : m ≤ r) (hF : O r F) :
    ∃ L : (Fin 3 → G) → G,
      L 1 = 1 ∧
      (∀ q : Fin 3 → G, (∀ a, level m (q a)) → L q ∈ N) ∧
      (∀ (q' q : Fin 3 → G) (ℓ : ℕ), 2 ≤ ℓ →
        (∀ a, level ℓ (q' a * (q a)⁻¹)) → level ℓ (L q' * (L q)⁻¹)) ∧
      (∀ (s : ℕ) (H : R), m ≤ s → O s H → ∀ q : Fin 3 → G,
        (∀ a, level m (q a)) → ∃ q' : Fin 3 → G,
          (∀ a, level m (q' a)) ∧ (∀ a, level s (q' a * (q a)⁻¹)) ∧
          symbol (d+r+s) (L q' * (L q)⁻¹) (vec j (F*H*v i))) := by
  have h₀ := symbol.make (deep_vec i hF) (by omega)
  have h₁ := symbol.make (deep_vec i (hF.mul (O.X i))) (by omega)
  have h₂ := symbol.make (deep_vec i (hF.mul ((O.X i).pow 2))) (by omega)
  have n₀ := cmt_mem hn hg (h₀.level.mono hr)
  have n₁ := cmt_mem hn hg (h₁.level.mono (by omega))
  have n₂ := cmt_mem hn hg (h₂.level.mono (by omega))
  refine ⟨_, prod3_one _ _ _, prod3_mem hn n₀ n₁ n₂, fun q' q _ hℓ h =>
    prod3_congr _ _ _ q' q hℓ h, ?_⟩
  intro s H hs hH q hq
  have ha := hp.cmt h₀ hd (by omega)
  have hb := hp.cmt h₁ hd (by omega)
  have hc := hp.cmt h₂ hd (by omega)
  rw [show d+(r+1*2)-1=d+(r+2)-1 by omega] at hc
  obtain ⟨q',hq',hqq,t⟩ := update (i := i) (j := j) ha hb hc hd (by omega)
    (by omega) hm hs (hH.mul_left (factor i j)) q hq
  rw [bracket_three, show factor i j * F * (factor i j * H) * v i = F * H * v i by
    rw [show factor i j * F * (factor i j * H) = factor i j * factor i j * (F*H) by ring,
      factor_sq, one_mul]] at t
  exact ⟨q',hq',hqq,t⟩

theorem scalable {N : Subgroup G} {m : ℕ} (hm : 2 ≤ m) (hn : NormalIn N m) :
    Scalable N m := by
  intro d v g hd hg hp i j r s F H hr hs hF hH
  obtain ⟨L,h1,hmem,_,hstep⟩ := channel hm hn hd hg hp i j hr hF
  obtain ⟨q,hq,_,t⟩ := hstep s H hs hH 1 (fun _ => level.one _)
  rw [h1, inv_one, mul_one] at t
  exact ⟨L q,hmem q hq,t⟩

theorem triple {N : Subgroup G} {m d : ℕ} {g : G} {i : Bool}
    (hm : 2 ≤ m) (hn : NormalIn N m) (hd : 2 ≤ d) (hg : g ∈ N)
    (hp : symbol d g (vec i (X i ^ d))) (j : Bool) :
    ∃ L : (Fin 3 → G) → G,
      L 1 = 1 ∧
      (∀ q : Fin 3 → G, (∀ a, level m (q a)) → L q ∈ N) ∧
      (∀ (q' q : Fin 3 → G) (ℓ : ℕ), 2 ≤ ℓ →
        (∀ a, level m (q' a)) → (∀ a, level m (q a)) →
        (∀ a, level ℓ (q' a * (q a)⁻¹)) → level ℓ (L q' * (L q)⁻¹)) ∧
      (∀ (s : ℕ) (H : R), m ≤ s → O s H → ∀ q : Fin 3 → G,
        (∀ a, level m (q a)) → ∃ q' : Fin 3 → G,
          (∀ a, level m (q' a)) ∧ (∀ a, level s (q' a * (q a)⁻¹)) ∧
          symbol (d+m+s) (L q' * (L q)⁻¹) (vec j (X i ^ (d+m) * H))) := by
  have hF : O m ((X i : R) ^ m) := by simpa using (O.X i).pow m
  obtain ⟨L,h1,hmem,hcong,hstep⟩ := channel hm hn hd hg hp i j le_rfl hF
  refine ⟨L,h1,hmem,fun q' q n h _ _ => hcong q' q n h, ?_⟩
  intro s H hs hH q hq
  obtain ⟨q',hq',hdiff,t⟩ := hstep s H hs hH q hq
  rw [show (X i : R) ^ m * H * vec i (X i ^ d) i = X i ^ (d+m) * H by
    simp only [vec, ite_true, pow_add]; ring] at t
  exact ⟨q', hq', hdiff, t⟩
end K20111
