import K2148.IsolationDef
import K2148.SeparatorMetric

/-!
# From a geodesic crossing to the forced entrance position

A shortcut coset has diameter at most one. On any geodesic crossing it,
the entrance and exit have to minimize the respective endpoint distances.
-/

namespace K2148.Cay
variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {K : ℕ}

theorem Isolation.forced (hi : X.Isolation Y H K) (hs : X.Shortcuts Y H) :
    X.Forced Y H K := by
  intro U a b x y hx hy hxy
  have path (p : ℕ → G) (hp : Y.Geo p (Y.d a b)) (hp0 : p 0 = a)
      (hpb : p (Y.d a b) = b) : Y.Cross U a b ∧ At U (p (Y.dist a U)) := by
    obtain ⟨i, hi', h₁, h₂⟩ := hi U a b x y hx hy hxy p _ hp hp0 hpb
    have hnear := Y.dist_le a h₁
    have hfar := Y.dist_le b h₂
    rw [Y.symm b (p (i+1))] at hfar
    have he := hp.start_dist hi'.le
    rw [hp0] at he
    have he' := hp.dist (show i+1 ≤ Y.d a b from hi') le_rfl
    rw [hpb] at he'
    have hd := hs.diameter a b U
    have hpos : Y.dist a U = i := by omega
    exact ⟨by unfold Cross; omega, by rwa [hpos]⟩
  constructor
  · obtain ⟨p, hp, hp0, hpb⟩ := Y.geodesic a b
    exact (path p hp hp0 hpb).1
  · intro z hz he
    obtain ⟨p, hp, hp0, hpb, hpz⟩ := Y.geodesic_through hz
    rw [he] at hpz
    simpa only [hpz] using (path p hp hp0 hpb).2

end K2148.Cay
