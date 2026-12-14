import K1254.Realization
import K1254.Conj
import K1254.Perturb

/-! Three comparisons cannot persist under a local change of just one input. -/
namespace K1254
variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
variable {Φ : CSub (Gr Idx) ≃o CSub A} {x y : A}

namespace Probe
omit [IsOrderedAddMonoid A]
variable (d : Probe Φ x y) {i j k : Idx}

theorem first_two (h : k ∉ d.pos.used ∧ k ∉ d.neg.used) (a b c : W) :
    d.tied (tri i j k a b c) ↔ d.tied (pair i j a b) := by
  rw [tied, tied, no₃ d.pos h.1, no₃ d.neg h.2]

theorem outer_two (h : j ∉ d.pos.used ∧ j ∉ d.neg.used) (a b c : W) :
    d.tied (tri i j k a b c) ↔ d.tied (pair i k a c) := by
  rw [tied, tied, no₂ d.pos h.1, no₂ d.neg h.2]

theorem last_two (h : i ∉ d.pos.used ∧ i ∉ d.neg.used) (a b c : W) :
    d.tied (tri i j k a b c) ↔ d.tied (pair j k b c) := by
  rw [tied, tied, no₁ d.pos h.1, no₁ d.neg h.2]

theorem preserve (r z : ℝ) (H : ℝ → ℝ) (h : ∀ t, H (t+z) = H t)
    (h0 : d.tied (line i k r z)) : d.tied (pair i k (tilt r H) (R z)) :=
  ⟨conj_fix _ _ _ _ _ _ h h0.1, conj_fix _ _ _ _ _ _ h h0.2⟩
end Probe

namespace Rep
variable (u : Rep Φ) {i j k : Idx}

theorem triangle (w : Idx → W) (p : ℕ)
    (hik : (u.test i k p).tied w) :
    (u.test i j 0).tied w ↔ (u.test j k p).tied w := by
  have h := ((u.test i k p).tie w).mp hik
  rw [Probe.tie, Probe.tie, zero_add, one_nsmul]
  exact ⟨fun e => ties_forward _ _ _ _ p e h, fun e => ties_back _ _ _ _ p h e⟩

theorem impossible (u : Rep Φ) : False := by
  obtain ⟨i, j, k, hij, hik, _, h₁, h₂, h₃⟩ := choose_three u.deps u.countable
  let d := u.test i j 0
  obtain ⟨r, hr, h0, hright⟩ := boundary (u.good hij 0)
  have hstart : d.tied (line i j r 1) := (d.F_tie i j r 1).mp h0
  have hmove : ∀ x, r < x → 0 < (d.pos.eval (pair i j (R x) (R 1))).r := by
    intro q hq
    have h : 0 < d.F i j q 1 := hright q hq
    exact lt_of_le_of_lt (W.r_le (d.neg_nn (line i j q 1))) (sub_pos.mp h)
  obtain ⟨D, hd⟩ := perturb hij d.pos hmove
  obtain ⟨p, z, H, _, hz, hper, hD⟩ := period (u.good hik) hr
    (fun z p _ => u.monotone i k r z p) (fun z p q _ => u.unique i k r z hr p q) D
  let e := u.test i k p
  let b := u.test j k p
  have ht : e.tied (line i k r z) := (e.F_tie i k r z).mp hz
  have hnew := e.preserve r z H hper ht
  let w := tri i j k (R r) (R 1) (R z)
  let v := tri i j k (tilt r H) (R 1) (R z)
  have hw : d.tied w := (d.first_two (u.misses h₁ 0) _ _ _).mpr hstart
  have he : e.tied w := (e.outer_two (u.misses h₂ p) _ _ _).mpr ht
  have hbw : b.tied w := (u.triangle w p he).mp hw
  have hbp : b.tied (pair j k (R 1) (R z)) :=
    (b.last_two (u.misses h₃ p) _ _ _).mp hbw
  have hbv : b.tied v := (b.last_two (u.misses h₃ p) _ _ _).mpr hbp
  have hev : e.tied v := (e.outer_two (u.misses h₂ p) _ _ _).mpr hnew
  have hv : d.tied v := (u.triangle v p hev).mpr hbv
  have hend : d.tied (pair i j (tilt r H) (R 1)) :=
    (d.first_two (u.misses h₁ 0) _ _ _).mp hv
  exact hd H hD hend.1

end Rep
end K1254
