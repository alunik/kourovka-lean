import K1341.MarkerData
import K1341.Predicates

/-! Exact unary predicates along a cyclic centralizer in a subgroup of a free ultrapower. -/

namespace K1341
namespace Marker

open FreeGroup (of)
open Filter

noncomputable section

variable {S : ℕ → Set ℤ} {f : ℕ → F}

theorem comm_eventually (x : subgroup S) (w : F) (hf : x.val = Germ.ofFun f)
    (h : x * diag S w = diag S w * x) :
    ∀ᶠ k : ℕ in filt, f k * w = w * f k := by
  have e := congrArg Subtype.val h
  change x.val * Germ.const w = Germ.const w * x.val at e
  rw [hf] at e
  change (Germ.ofFun (fun k => f k * w) : Ambient) = Germ.ofFun (fun k => w * f k) at e
  exact Germ.coe_eq.mp e

theorem diag_inj (S : ℕ → Set ℤ) : Function.Injective (diag S) := by
  intro x y h
  have e := congrArg Subtype.val h
  change (Germ.const x : Ambient) = Germ.const y at e
  exact Germ.const_inj.mp e

theorem a_inj (S : ℕ → Set ℤ) :
    Function.Injective fun m : ℤ => diag S (of 0) ^ m := by
  intro m n h
  change diag S (of 0) ^ m = diag S (of 0) ^ n at h
  rw [← map_zpow, ← map_zpow] at h
  simpa using congrArg (exponent 0) (diag_inj S h)

theorem central_a (S : ℕ → Set ℤ) (x : subgroup S)
    (h : x * diag S (of 0) = diag S (of 0) * x) :
    ∃ z : ℤ, x = diag S (of 0) ^ z := by
  obtain ⟨f,hg,hf⟩ := x.property
  obtain ⟨u,hu⟩ := hg.a
  refine ⟨u, ?_⟩
  rw [← map_zpow]
  apply Subtype.ext
  change x.val = Germ.const _
  rw [hf]
  apply Germ.coe_eq.mpr
  refine (comm_eventually x (of 0) hf h).mono ?_
  intro k hk
  obtain ⟨z,hz⟩ := genCentral 0 _ hk
  have hzu : z = u := by simpa [hz] using hu k
  exact hzu ▸ hz

theorem central_unmarked (i : ℕ) (m : ℤ) (hm : m ∉ S i) (x : subgroup S)
    (h : x * diag S (word i m) = diag S (word i m) * x) :
    ∃ z : ℤ, x = diag S (word i m) ^ z := by
  obtain ⟨f,hg,hf⟩ := x.property
  obtain ⟨p,hp⟩ := hg.tests i m hm
  refine ⟨-(p (0,0)).2, ?_⟩
  rw [← map_zpow]
  apply Subtype.ext
  change x.val = Germ.const _
  rw [hf]
  apply Germ.coe_eq.mpr
  refine (comm_eventually x (word i m) hf h).mono ?_
  intro k hk
  obtain ⟨z,hz⟩ := wordCentral i m _ hk
  have hh := hp k
  rw [hz, map_zpow] at hh
  have ht : (0,-z) = p (0,0) := (test_hit_pow i m z).symm.trans (by rw [hh])
  change f k = word i m ^ (-(p (0,0)).2)
  rw [← ht]
  simpa using hz

theorem parity (G : Type) [Group G] (w : G) (z : ℤ) :
    (∃ y : G, y ^ 2 = w ^ z) ∨ (∃ y : G, y ^ 2 = w * w ^ z) := by
  by_cases h : z % 2 = 0
  · left
    refine ⟨w ^ (z / 2), ?_⟩
    rw [sq, ← zpow_add, show z / 2 + z / 2 = z by omega]
  · right
    refine ⟨w ^ ((1 + z) / 2), ?_⟩
    rw [sq, ← zpow_add, show (1+z)/2 + (1+z)/2 = 1+z by omega, zpow_add, zpow_one]

theorem not_mark_unmarked (i : ℕ) (m : ℤ) (hm : m ∉ S i) :
    ¬ Mark (diag S (word i m)) := by
  rintro ⟨t,ht,h₁,h₂⟩
  obtain ⟨z,rfl⟩ := central_unmarked i m hm t ht
  exact (parity _ _ z).elim h₁ h₂

/-- Distinct affine slopes cannot agree on a nonprincipal ultrafilter. -/
theorem slope (u v ε : ℤ)
    (h : ∀ᶠ k : ℕ in filt, 2 * (u + 2 * (k : ℤ) * v) = 2 * (k : ℤ) + ε) : False := by
  have he : ∀ᶠ k : ℕ in filt, (k : ℤ) * (4 * v - 2) = ε - 2 * u := by
    refine h.mono ?_
    intro k hk
    calc
      _ = 2 * (u + 2 * (k : ℤ) * v) - 2 * (k : ℤ) - 2 * u := by ring
      _ = _ := by rw [hk]; ring
  obtain ⟨k,hk⟩ := he.exists
  have hgt : ∀ᶠ l in filt, k < l :=
    (eventually_gt_atTop k).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨l,hl,hkl⟩ := (he.and hgt).exists
  have hne : 4 * v - 2 ≠ 0 := by omega
  have := mul_right_cancel₀ hne (hk.trans hl.symm)
  omega

theorem no_square (x : subgroup S) (f : ℕ → F) (hf : x.val = Germ.ofFun f)
    (ε : ℤ) (hb : ∀ k, exponent 1 (f k) = 2 * (k : ℤ) + ε) :
    ¬ ∃ y : subgroup S, y ^ 2 = x := by
  rintro ⟨y,hy⟩
  obtain ⟨g,hg,hgy⟩ := y.property
  obtain ⟨u,v,huv⟩ := hg.b
  have e := congrArg Subtype.val hy
  change y.val ^ 2 = x.val at e
  rw [hf,hgy] at e
  change (Germ.ofFun (fun k => g k ^ 2) : Ambient) = Germ.ofFun f at e
  apply slope u v ε
  refine (Germ.coe_eq.mp e).mono ?_
  intro k hk
  have h' := congrArg (exponent 1) hk
  simpa [huv,hb] using h'

theorem mark_marked (i : ℕ) (m : ℤ) (hm : m ∈ S i) :
    Mark (diag S (word i m)) := by
  refine ⟨marked hm, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (Germ.ofFun (fun k => word i m ^ (2 * k) * word i m) : Ambient) =
      Germ.ofFun (fun k => word i m * word i m ^ (2 * k))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun k => (Commute.refl _).pow_left _)
  · exact no_square _ (markedSeq i m) rfl 0 (by simp [markedSeq])
  · refine no_square _ (fun k => word i m * markedSeq i m k) rfl 1 ?_
    intro k
    simp [markedSeq, add_comm]

theorem realizes (S : ℕ → Set ℤ) :
    Realizes S (diag S (of 0)) (diag S (of 1)) (fun i => diag S (of (i + 2))) := by
  refine ⟨a_inj S, central_a S, ?_⟩
  intro i m
  have he : diag S (of 1) * diag S (of 0) ^ m * diag S (of (i+2)) *
      (diag S (of 0) ^ m)⁻¹ = diag S (word i m) := by
    simp [word, tail, mul_assoc]
  rw [he]
  exact ⟨fun h => by_contra fun h' => not_mark_unmarked i m h' h, mark_marked i m⟩

end
end Marker

theorem marker (S : ℕ → Set ℤ) :
    ∃ (H : Subgroup (Filter.Germ (Filter.hyperfilter ℕ).toFilter (FreeGroup ℕ)))
      (a b : H) (c : ℕ → H), Realizes S a b c :=
  ⟨Marker.subgroup S, _, _, _, Marker.realizes S⟩

end K1341
