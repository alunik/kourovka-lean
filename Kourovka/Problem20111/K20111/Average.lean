import K20111.AverageTop
import K20111.AverageConj

/-! Producing pure powers in an abstract subgroup by averaging translates. -/
noncomputable section
namespace K20111
open MvPowerSeries
open Average

private lemma averaged_symbol {N : Subgroup G} {m l h L u : ℕ}
    {g : G} {f : R} (i : Bool) (hm : 2 ≤ m) (hn : NormalIn N m)
    (hg : g ∈ N) (hh : 2 ≤ h) (hs : symbol h g (vec i f))
    (hd : O L (disc i m l))
    (hprod : u+1 ≤ h+h-1) (htail : u+1 ≤ L + (h+1+1-Fintype.card (Idx l)))
    (havg : O (u+1) (avg i hm l f - X i ^ u)) :
    ∃ a ∈ N, symbol u a (vec i (X i ^ u)) := by
  obtain ⟨a,ha,he⟩ := avg_N i hm l hn hg hh hs.level
  refine ⟨a, ha, deep_vec i (ox i u), (he.mono hprod).trans ?_⟩
  intro j
  have h₀ := (avg_ord i hm hd (hs.2 j)).mono htail
  rw [Pi.sub_apply, map_sub] at h₀
  rw [Pi.sub_apply]
  by_cases hj : j = i
  · subst j
    simp only [vec, ite_true] at h₀ ⊢
    simpa only [sub_add_sub_cancel] using h₀.add havg
  · simpa only [vec, ite_eq_right hj, map_zero] using h₀

/-- Extract a pure power in the desired coordinate. The scale includes the
inverse of the leading coefficient of the translation sum. -/
theorem pure {N : Subgroup G} {m : ℕ} (hm : 2 ≤ m) (hn : NormalIn N m)
    (hs : Scalable N m) (hne : N ≠ ⊥) (i : Bool) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ g ∈ N, symbol d g (vec i (X i ^ d)) := by
  obtain ⟨g,hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨d,hd,hl,j,hj⟩ := initial (g : G) (fun he => hg (Subtype.ext he))
  obtain ⟨a,ha⟩ := top_exists i (hl j) hj
  let l := d
  let q := Fintype.card (Idx l)
  have hq : d < q := card_idx d
  have he : a i + a (!i) = d := (deg i a).symm.trans ha.degree
  let B := q - 1 - a (!i)
  have hb : B + a (!i) + 1 = Fintype.card (Idx l) := by change B + a (!i) + 1 = q; unfold B; omega
  obtain ⟨L, _, c, hc, hD⟩ := lead_disc i hm l
  let r := m + L + 2
  let z := (coeff a (disp g j) * c)⁻¹
  have hr : m ≤ r := by unfold r; omega
  obtain ⟨p,hp,hps⟩ := hs hd g.property (part_symbol hl) j i hr (Nat.le_add_right m B)
    ((ox i r).mul_left (C z)) ((ox i m).mul (ox (!i) B))
  have ht : C z * X i ^ r * (X i ^ m * X (!i) ^ B) = term i z (r+m) B := by
    rw [term, pow_add]; ring
  rw [ht] at hps
  let u := r+m+a i+L
  refine ⟨u, by unfold u; omega, averaged_symbol i hm hn hp (by omega) hps hD.ord
    (by unfold u r; omega) (by unfold u; omega) ?_⟩
  exact ha.avg_power hm hb (r+m) hc hD

end K20111
