import K2148.IsolationDef
import K2148.NearProjection
import Mathlib.Data.Finset.Max

/-!
# Isolating a coset on a shortcut geodesic

The projection has bounded change on each edge and on every subpath far
from the coset. The part between the first and last close vertices has
bounded length since the coset has shortcut diameter at most one.
-/

namespace K2148.Cay

variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {D R C L : ℕ}

/-- A path with bounded steps, bounded excursions and a short middle. -/
private theorem path_bound (q : ℕ → G) (near : ℕ → Prop) {A B W : ℕ}
    (step : ∀ i < L, X.d (q i) (q (i+1)) ≤ W)
    (far : ∀ i j, i ≤ j → j ≤ L → (∀ k, i ≤ k → k ≤ j → ¬ near k) →
      X.d (q i) (q j) ≤ A)
    (middle : ∀ i j, i ≤ j → j ≤ L → near i → near j → j - i ≤ B) :
    X.d (q 0) (q L) ≤ 2 * (A + W) + B * W := by
  classical
  let S := (Finset.range (L+1)).filter near
  have hS (k : ℕ) : k ∈ S ↔ k ≤ L ∧ near k := by simp [S, Nat.lt_succ_iff]
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi, hmin⟩ := S.exists_min_image id hn
    obtain ⟨j, hj, hmax⟩ := S.exists_max_image id hn
    simp only [id_eq] at hmin hmax
    have hij := hmin j hj
    obtain ⟨hiL, hni⟩ := (hS i).mp hi
    obtain ⟨hjL, hnj⟩ := (hS j).mp hj
    have hleft : X.d (q 0) (q i) ≤ A + W := by
      cases i with
      | zero => rw [X.self]; omega
      | succ i =>
        have hf := far 0 i (Nat.zero_le _) (by omega) (by
          intro k _ hk hnk
          have := hmin k ((hS k).mpr ⟨by omega, hnk⟩)
          omega)
        exact (X.tri _ (q i) _).trans (Nat.add_le_add hf (step i hiL))
    have hright : X.d (q j) (q L) ≤ W + A := by
      by_cases hj' : j = L
      · rw [hj', X.self]; omega
      have hf := far (j+1) L (by omega) le_rfl (by
        intro k hk hkL hnk
        have := hmax k ((hS k).mpr ⟨hkL, hnk⟩)
        omega)
      exact (X.tri _ (q (j+1)) _).trans (Nat.add_le_add (step j (by omega)) hf)
    have walk (k : ℕ) (hik : i ≤ k) (hk : k ≤ L) :
        X.d (q i) (q k) ≤ (k - i) * W := by
      induction k with
      | zero =>
        have : i = 0 := by omega
        rw [this, X.self]
        exact Nat.zero_le _
      | succ k ih =>
        by_cases he : i = k + 1
        · rw [he, X.self]
          exact Nat.zero_le _
        rw [show k + 1 - i = k - i + 1 by omega, Nat.add_mul, Nat.one_mul]
        exact (X.tri _ (q k) _).trans (Nat.add_le_add (ih (by omega) (by omega)) (step k hk))
    have hmid := (walk j hij hjL).trans (Nat.mul_le_mul_right W (middle i j hij hjL hni hnj))
    have := X.tri (q 0) (q i) (q j)
    have := X.tri (q 0) (q j) (q L)
    omega
  · have := far 0 L (Nat.zero_le _) le_rfl (fun k _ hk hnk => hn ⟨k, (hS k).mpr ⟨hk, hnk⟩⟩)
    omega

private noncomputable def foot (X : Cay G) (a : G) (U : G ⧸ H) : G :=
  Classical.choose (X.nearest a U)

private theorem foot_near (X : Cay G) (a : G) (U : G ⧸ H) : X.Nearest a U (X.foot a U) :=
  Classical.choose_spec (X.nearest a U)

private theorem foot_of_mem (X : Cay G) {a : G} {U : G ⧸ H} (ha : At U a) :
    X.foot a U = a :=
  (X.sep ((X.foot_near a U).2.trans (X.dist_zero.mpr ha))).symm

/-- Any two visits to the specified neighborhood are close in path time. -/
private theorem short_middle (hs : X.Shortcuts Y H) {p : ℕ → G} (hg : Y.Geo p L)
    (U : G ⧸ H) (M : ℕ) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ L)
    (hiU : Y.dist (p i) U ≤ M) (hjU : Y.dist (p j) U ≤ M) :
    j - i ≤ 2 * M + 1 := by
  obtain ⟨u, hu, hi⟩ := Y.nearest (p i) U
  obtain ⟨v, hv, hvj⟩ := Y.nearest (p j) U
  have huv := (hs u v).mpr (.inr (hu.trans hv.symm))
  have := hg.dist hij hj
  have := Y.tri (p i) u v
  have := Y.tri (p i) v (p j)
  rw [Y.symm v (p j)] at this
  omega

/-- Far subpaths have bounded projection to the designated coset. -/
private theorem far_bound (ht : X.Thin D) (hc : X.Convex H R) (hs : X.Shortcuts Y H)
    (close : ∀ {q : ℕ → G} {l : ℕ}, Y.Geo q l → ∀ z, X.Between (q 0) (q l) z →
      ∃ i ≤ l, Y.d z (q i) ≤ C)
    {p : ℕ → G} (hg : Y.Geo p L) (U : G ⧸ H)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ L)
    (far : ∀ k, i ≤ k → k ≤ j → ¬ Y.dist (p k) U ≤ C + R + 2*D) :
    X.d (X.foot (p i) U) (X.foot (p j) U) ≤ 2 * (R + 4 * D + 1) := by
  by_contra hbig
  obtain ⟨z, hz, _, hzU⟩ := near_projection ht hc (X.foot_near (p i) U)
    (X.foot_near (p j) U) (by omega)
  obtain ⟨k, hk, hzk⟩ := close (hg.subpath hij hj) z (by simpa [Nat.add_sub_of_le hij] using hz)
  change Y.d z (p (i+k)) ≤ C at hzk
  apply far (i+k) (by omega) (by omega)
  have hn := X.foot_near z U
  have hle := (Y.dist_le z hn.1).trans ((hs.le _ _).trans hn.2.le)
  have := Y.dist_tri (p (i+k)) z U
  rw [Y.symm (p (i+k)) z] at this
  omega

/-- Any shortcut geodesic avoiding a coset edge has bounded projection to it. -/
private theorem avoided_bound (hp : X.Proper) (ht : X.Thin D) (hc : X.Convex H R)
    (hs : X.Shortcuts Y H)
    (hm : ∀ g : G, g ∉ H → Set.Finite {h : G | h ∈ H ∧ g⁻¹ * h * g ∈ H})
    (close : ∀ {q : ℕ → G} {l : ℕ}, Y.Geo q l → ∀ z, X.Between (q 0) (q l) z →
      ∃ i ≤ l, Y.d z (q i) ≤ C) :
    ∃ B : ℕ, ∀ (U : G ⧸ H) (p : ℕ → G) (L : ℕ), Y.Geo p L →
      (∀ i < L, ¬ (At U (p i) ∧ At U (p (i+1)))) →
      X.d (X.foot (p 0) U) (X.foot (p L) U) ≤ B := by
  obtain ⟨W, hW⟩ := projection_step hp ht hc hs hm
  refine ⟨2 * (2 * (R + 4 * D + 1) + W) + (2 * (C + R + 2 * D) + 1) * W, ?_⟩
  intro U p L hg avoid
  refine path_bound (fun i => X.foot (p i) U) (fun i => Y.dist (p i) U ≤ C + R + 2 * D)
    (L := L) ?_ (far_bound ht hc hs close hg U) (short_middle hs hg U _)
  intro i hi
  exact hW U _ _ _ _ (X.foot_near _ _) (X.foot_near _ _) (hg.1 i hi) (avoid i hi)

/-- Apply the avoided-edge bound to the given path and to both paths to
nearest representatives. These three estimates use the same projection. -/
theorem isolation_of_close (hp : X.Proper) (ht : X.Thin D) (hc : X.Convex H R)
    (hs : X.Shortcuts Y H)
    (hm : ∀ g : G, g ∉ H → Set.Finite {h : G | h ∈ H ∧ g⁻¹ * h * g ∈ H})
    (close : ∀ {q : ℕ → G} {l : ℕ}, Y.Geo q l → ∀ z, X.Between (q 0) (q l) z →
      ∃ i ≤ l, Y.d z (q i) ≤ C) :
    ∃ K : ℕ, X.Isolation Y H K := by
  obtain ⟨B, bound⟩ := avoided_bound hp ht hc hs hm close
  have nearest_bound (U : G ⧸ H) (a x : G) (hx : Y.Nearest a U x) :
      X.d (X.foot a U) x ≤ B := by
    obtain ⟨p, hg, h0, hl⟩ := Y.geodesic a x
    have avoid : ∀ i < Y.d a x, ¬ (At U (p i) ∧ At U (p (i+1))) := by
      intro i hi h
      have ht := hg.start_dist hi.le
      rw [h0] at ht
      have hm := Y.dist_le a h.1
      have := hx.2
      omega
    simpa only [h0, hl, X.foot_of_mem hx.1] using bound U p _ hg avoid
  refine ⟨3 * B, ?_⟩
  intro U a b x y hx hy hxy p L hg h0 hl
  by_contra he
  have avoid : ∀ i < L, ¬ (At U (p i) ∧ At U (p (i+1))) :=
    fun i hi h => he ⟨i, hi, h⟩
  have hb := bound U p L hg avoid
  rw [h0, hl] at hb
  have := nearest_bound U a x hx
  rw [X.symm (X.foot a U) x] at this
  have := nearest_bound U b y hy
  have := X.tri x (X.foot a U) (X.foot b U)
  have := X.tri x (X.foot b U) y
  omega

end K2148.Cay
