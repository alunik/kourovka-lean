import K2148.Separators

/-!
# Comparing coset crossings on oppositely oriented geodesics

A large jump well inside one side forces a crossing of the same coset
on the opposite side. The distances from paired endpoints control the
change of jump size and position. The distance between two such jumps
is unchanged, because the intervening subpath realizes the minimum
distance between the two cosets.
-/

namespace K2148.Cay
variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {K : ℕ}
  {p q : ℕ → G} {N d i j k l : ℕ} {U V : G ⧸ H}

/-- The two ends of a coset edge are nearest representatives for the
two endpoints of the geodesic. -/
theorem Shortcuts.jump_nearest (hs : X.Shortcuts Y H) (hp : Y.Geo p N) (hi : i < N)
    (hu : At U (p i)) (hu' : At U (p (i+1))) :
    Y.Nearest (p 0) U (p i) ∧ Y.Nearest (p N) U (p (i+1)) := by
  have h₁ := Y.dist_le (p 0) hu
  have h₂ := Y.dist_le (p N) hu'
  have h₃ := hs.diameter (p 0) (p N) U
  have h₄ := hp.start_dist hi.le
  have h₅ : Y.d (p N) (p (i+1)) = N - (i+1) :=
    (Y.symm _ _).trans (hp.dist hi le_rfl)
  rw [hp.2] at h₃
  exact ⟨⟨hu, by omega⟩, ⟨hu', by omega⟩⟩

/-- A connector too short to traverse the coset has projections at
distance at most the isolation bound. -/
theorem Forced.short_projection (hf : X.Forced Y H K) {a b x y : G}
    (hx : Y.Nearest a U x) (hy : Y.Nearest b U y)
    (hd : Y.d a b ≤ Y.dist a U) : X.d x y ≤ K := by
  by_contra! h
  have hc := (hf U a b x y hx hy h).1
  unfold Cross at hc
  omega

/-- Apply the vertex part of the forced crossing property in both
orientations to locate the entire edge. -/
theorem Forced.jump (hf : X.Forced Y H K) (hq : Y.Geo q N) {x y : G}
    (hx : Y.Nearest (q 0) U x) (hy : Y.Nearest (q N) U y) (hxy : K < X.d x y) :
    ∃ j < N, At U (q j) ∧ At U (q (j+1)) := by
  obtain ⟨hc, he⟩ := hf U _ _ x y hx hy hxy
  have he' := (hf U _ _ y x hy hx (by rwa [X.symm])).2
  unfold Cross at hc
  rw [hq.2] at hc
  let j := Y.dist (q 0) U
  have hj : j < N := by unfold j; omega
  refine ⟨j, hj, he _ (hq.between hj.le) (hq.start_dist hj.le), he' _ ?_ ?_⟩
  · have hb := hq.between (show j+1 ≤ N from hj)
    unfold Between at hb ⊢
    rw [Y.symm (q N) (q (j+1)), Y.symm (q (j+1)) (q 0), Y.symm (q N) (q 0)]
    omega
  · rw [Y.symm, hq.dist (show j+1 ≤ N from hj) le_rfl]
    unfold j
    omega

private theorem opposite_lengths (X : Cay G) {a b x y : G}
    (ha : X.d a y ≤ K) (hb : X.d b x ≤ K) :
    X.d a b ≤ X.d x y + 2*K ∧ X.d x y ≤ X.d a b + 2*K := by
  have h₁ := X.tri a y b
  have h₂ := X.tri y x b
  have h₃ := X.tri x b y
  have h₄ := X.tri b a y
  rw [X.symm y b] at h₁
  rw [X.symm y b, X.symm y x, X.symm x b] at h₂
  rw [X.symm x b] at h₃
  rw [X.symm b a] at h₄
  omega

/-- A large interior jump persists on the opposite geodesic. The final
four inequalities compare the two lengths and the two positions. -/
theorem Forced.jump_compare (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (hp : Y.Geo p N) (hq : Y.Geo q N)
    (ha : Y.d (p 0) (q N) ≤ d) (hb : Y.d (p N) (q 0) ≤ d)
    (hi : d < i) (hi' : d+i+1 < N) (hu : At U (p i)) (hu' : At U (p (i+1)))
    (hbig : 10*K < X.d (p i) (p (i+1))) :
    ∃ j < N, At U (q j) ∧ At U (q (j+1)) ∧
      X.d (p i) (p (i+1)) ≤ X.d (q j) (q (j+1)) + 2*K ∧
      X.d (q j) (q (j+1)) ≤ X.d (p i) (p (i+1)) + 2*K ∧
      i+j+1 ≤ N+d ∧ N ≤ i+j+1+d := by
  have hiN : i < N := by omega
  obtain ⟨hp₁, hp₂⟩ := hs.jump_nearest hp hiN hu hu'
  have ha' : Y.dist (p 0) U = i := hp₁.2.symm.trans (hp.start_dist hiN.le)
  have hb' : Y.dist (p N) U = N - (i+1) :=
    hp₂.2.symm.trans ((Y.symm _ _).trans (hp.dist hiN le_rfl))
  have comp {x y : G} (hx : Y.Nearest (q 0) U x) (hy : Y.Nearest (q N) U y) :=
    opposite_lengths X (hf.short_projection hp₁ hy (by omega))
      (hf.short_projection hp₂ hx (by omega))
  obtain ⟨x, hx⟩ := Y.nearest (q 0) U
  obtain ⟨y, hy⟩ := Y.nearest (q N) U
  have hxy : K < X.d x y := by
    have := (comp hx hy).1
    omega
  obtain ⟨j, hj, hv, hv'⟩ := hf.jump hq hx hy hxy
  obtain ⟨hq₁, hq₂⟩ := hs.jump_nearest hq hj hv hv'
  obtain ⟨h₁, h₂⟩ := comp hq₁ hq₂
  have hj' : Y.dist (q 0) U = j := hq₁.2.symm.trans (hq.start_dist hj.le)
  have h₃ := Y.dist_tri (p N) (q 0) U
  have h₄ := Y.dist_tri (q 0) (p N) U
  rw [Y.symm (q 0) (p N)] at h₄
  exact ⟨j, hj, hv, hv', h₁, h₂, by omega, by omega⟩

/-- Traveling from the entrance of one coset to the exit of the next
via arbitrary representatives gives a lower bound on their distance. -/
theorem Shortcuts.gap_le (hs : X.Shortcuts Y H) (hp : Y.Geo p N)
    (hik : i < k) (hk : k < N) (hpi : At U (p i)) (hpk' : At V (p (k+1)))
    {x y : G} (hx : At U x) (hy : At V y) : k-i ≤ Y.d x y + 1 := by
  have hd := hp.dist (show i ≤ k+1 by omega) (show k+1 ≤ N from hk)
  have h₁ := hs.same hpi hx
  have h₂ := hs.same hy hpk'
  have h₃ := Y.tri (p i) x (p (k+1))
  have h₄ := Y.tri x y (p (k+1))
  omega

/-- Two matched crossings in opposite orders have equal spacing. -/
theorem Shortcuts.jump_gap (hs : X.Shortcuts Y H) (hp : Y.Geo p N) (hq : Y.Geo q N)
    (hik : i < k) (hk : k < N) (hlj : l < j) (hj : j < N)
    (hpi : At U (p i)) (hpi' : At U (p (i+1)))
    (hpk : At V (p k)) (hpk' : At V (p (k+1)))
    (hqj : At U (q j)) (hqj' : At U (q (j+1)))
    (hql : At V (q l)) (hql' : At V (q (l+1))) : k-i = j-l := by
  have h₁ := hs.gap_le hp hik hk hpi hpk' hqj hql'
  have h₂ := hs.gap_le hq hlj hj hql hqj' hpk hpi'
  rw [Y.symm, hq.dist (show l+1 ≤ j from hlj) hj.le] at h₁
  rw [Y.symm, hp.dist (show i+1 ≤ k from hik) hk.le] at h₂
  omega

end K2148.Cay
