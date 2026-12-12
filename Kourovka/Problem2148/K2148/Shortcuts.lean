import K2148.Bisect

/-!
# Thinness after adding coset shortcuts

Fix a specific geodesic in the new metric. The least radius covering
the old interval by that path improves by bisection unless it is already
uniformly bounded. No finiteness of intervals or balls is required.
-/
namespace K2148.Cay

variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G}
  {D R C L M : ℕ} {p : ℕ → G}

namespace Shortcuts

private def Slow (X Y : Cay G) (C : ℕ) : Prop :=
  ∀ {q : ℕ → G} {n : ℕ}, Y.Walk q n → ∀ z, X.Between (q 0) (q n) z →
    ∃ i ≤ n, Y.d z (q i) ≤ C + n/16

private def Covers (X Y : Cay G) (p : ℕ → G) (L M : ℕ) : Prop :=
  ∀ z, X.Between (p 0) (p L) z → ∃ i ≤ L, Y.d z (p i) ≤ M

private theorem flip {a b z : G} (h : X.Between a b z) : X.Between b a z := by
  unfold Between at *
  rw [X.symm b z, X.symm z a, X.symm b a]
  omega

private theorem extend {a b z x : G} (hz : X.Between a b z)
    (hx : X.Between z b x) : X.Between a b x := by
  unfold Between at *
  have := X.tri a z x
  have := X.tri a x b
  omega

private theorem shorten {a b z x y : G} (hz : X.Between a b z)
    (hx : X.Between z a x) (hy : X.Between z b y) : X.Between x y z := by
  have hx' := flip hx
  unfold Between at *
  have := X.tri a x b
  have := X.tri x y b
  have := X.tri x z y
  omega

/-- Cut toward an endpoint at distance 2M if possible. Otherwise use
the endpoint itself as both the cut and the attachment point. -/
private theorem cut (hs : X.Shortcuts Y H) (hm : Covers X Y p L M)
    (z : G) (j : ℕ) (hj : j ≤ L)
    (hsub : ∀ x, X.Between z (p j) x → X.Between (p 0) (p L) x) :
    ∃ x i, i ≤ L ∧ X.Between z (p j) x ∧ Y.d x (p i) ≤ M ∧
      Y.d z x ≤ 2*M ∧ (x = p i ∨ Y.d z x = 2*M) := by
  by_cases h : 2*M ≤ Y.d z (p j)
  · obtain ⟨x, hx, hd⟩ := hs.intermediate z (p j) (2*M) h
    obtain ⟨i, hi, hxi⟩ := hm x (hsub x hx)
    exact ⟨x, i, hi, hx, hxi, hd.le, .inr hd⟩
  · exact ⟨p j, j, hj, by simp [Between, X.self], by rw [Y.self]; omega,
      by omega, .inl rfl⟩

/-- Two thin-triangle comparisons replace the cut segment by three
segments through the two attachment points. -/
private theorem three_sides (hs : X.Shortcuts Y H) (ht : X.Thin D)
    {x y z : G} (hz : X.Between x y z) (a b : G) :
    ∃ w, Y.d z w ≤ 2*D ∧
      (X.Between x a w ∨ X.Between a b w ∨ X.Between y b w) := by
  obtain ⟨w, hw, hzw⟩ := ht x y a z hz
  have hw' := (hs.le z w).trans hzw
  rcases hw with hw | hw
  · exact ⟨w, by omega, .inl hw⟩
  · obtain ⟨v, hv, hwv⟩ := ht a y b w hw
    have := (hs.le w v).trans hwv
    have := Y.tri z w v
    exact ⟨v, by omega, .inr (hv.imp_right flip)⟩

private theorem middle (hb : Slow X Y C) (hp : Y.Geo p L)
    {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) {z : G} (hz : X.Between (p i) (p j) z) :
    ∃ k ≤ L, Y.d z (p k) ≤ C + Y.d (p i) (p j) / 16 := by
  have aux (i j : ℕ) (h : i ≤ j) (hj : j ≤ L) (hz : X.Between (p i) (p j) z) :
      ∃ k ≤ L, Y.d z (p k) ≤ C + Y.d (p i) (p j) / 16 := by
    have hsub := hp.subpath h hj
    have hbet : X.Between (p (i+0)) (p (i+(j-i))) z := by
      rw [Nat.add_zero, Nat.add_sub_of_le h]
      exact hz
    obtain ⟨k, hk, hd⟩ := hb hsub.1 z hbet
    rw [hp.dist h hj]
    exact ⟨i+k, by omega, hd⟩
  rcases le_total i j with hij | hji
  · exact aux i j hij hj hz
  · rw [Y.symm (p i) (p j)]
    exact aux j i hji hi (flip hz)

/-- On an outer segment either the cut is itself on the chosen path
or a path of length at most M starting at distance 2M stays too far away. -/
private theorem outer (hb : Slow X Y C) (hlarge : 2*D+C+(6*M)/16 < M)
    {z w x a : G} (hc : Y.d z w ≤ 2*D) (hw : X.Between x a w)
    (hx : Y.d x a ≤ M) (he : x = a ∨ Y.d z x = 2*M) :
    Y.d z a ≤ 2*D+C+(6*M)/16 := by
  rcases he with he | he
  · subst x
    unfold Between at hw
    rw [X.self] at hw
    have : a = w := X.sep (by omega)
    rw [this]
    omega
  · obtain ⟨q, hq, h0, hn⟩ := Y.geodesic x a
    obtain ⟨k, hk, hdist⟩ := hb hq.1 w (by rw [h0, hn]; exact hw)
    have hk' := hq.start_dist hk
    rw [h0, Y.symm x (q k)] at hk'
    have := Y.tri z w (q k)
    have := Y.tri z (q k) x
    omega

private theorem improve (hs : X.Shortcuts Y H) (ht : X.Thin D) (hb : Slow X Y C)
    (hp : Y.Geo p L) (hm : Covers X Y p L M) (hlarge : 2*D+C+(6*M)/16 < M) :
    Covers X Y p L (2*D+C+(6*M)/16) := by
  intro z hz
  obtain ⟨x,i,hi,hx,hxi,hzx,hex⟩ := cut hs hm z 0 (Nat.zero_le _)
    (fun _ he => flip (extend (flip hz) he))
  obtain ⟨y,j,hj,hy,hyj,hzy,hey⟩ := cut hs hm z L le_rfl (fun _ he => extend hz he)
  obtain ⟨w, hzw, hw⟩ := three_sides hs ht (shorten hz hx hy) (p i) (p j)
  rcases hw with hw | hw | hw
  · exact ⟨i, hi, outer hb hlarge hzw hw hxi hex⟩
  · obtain ⟨k, hk, hd⟩ := middle hb hp hi hj hw
    have hij : Y.d (p i) (p j) ≤ 6*M := by
      have := Y.tri z x (p i)
      have := Y.tri z y (p j)
      have := Y.tri (p i) z (p j)
      have := Y.symm (p i) z
      omega
    have := Y.tri z w (p k)
    exact ⟨k, hk, by omega⟩
  · exact ⟨j, hj, outer hb hlarge hzw hw hyj hey⟩

/-- Every original interval lies uniformly close, in the new metric, to
each chosen geodesic with the same endpoints. -/
theorem close (hs : X.Shortcuts Y H) (ht : X.Thin D) (hc : X.Convex H R) :
    ∃ K : ℕ, ∀ {p : ℕ → G} {L : ℕ}, Y.Geo p L → ∀ z,
      X.Between (p 0) (p L) z → ∃ i ≤ L, Y.d z (p i) ≤ K := by
  obtain ⟨C, hb⟩ := hs.bisect ht hc
  refine ⟨4*D+2*C, ?_⟩
  intro p L hp
  let radii : Set ℕ := {m | Covers X Y p L m}
  have hn : radii.Nonempty := ⟨C + L/16, hb hp.1⟩
  let M := sInf radii
  have hm : Covers X Y p L M := Nat.sInf_mem hn
  have hsmall : M ≤ 2*D+C+(6*M)/16 := by
    by_contra! h
    exact h.not_ge (Nat.sInf_le (s := radii) (improve hs ht hb hp hm h))
  intro z hz
  obtain ⟨i, hi, hd⟩ := hm z hz
  exact ⟨i, hi, by omega⟩


/-- Match distance from the starting point in order to recover the
opposite direction of the comparison along the very same geodesic. -/
theorem reverse_close (hs : X.Shortcuts Y H) (ht : X.Thin D) (hc : X.Convex H R) :
    ∃ K : ℕ, ∀ {p : ℕ → G} {L : ℕ}, Y.Geo p L → ∀ i ≤ L,
      ∃ z, X.Between (p 0) (p L) z ∧ Y.d (p i) z ≤ K := by
  obtain ⟨K, hK⟩ := hs.close ht hc
  refine ⟨2*K, ?_⟩
  intro p L hp i hi
  obtain ⟨z, hz, hd⟩ := hs.intermediate (p 0) (p L) i (by rw [hp.2]; exact hi)
  obtain ⟨j, hj, hjz⟩ := hK hp z hz
  have hj' := hp.start_dist hj
  have hji : Y.d (p i) (p j) ≤ K := by
    rcases le_total i j with hij | hji
    · rw [hp.dist hij hj]
      have := Y.tri (p 0) z (p j)
      omega
    · rw [Y.symm, hp.dist hji hi]
      have := Y.tri (p 0) (p j) z
      have := Y.symm z (p j)
      omega
  have := Y.tri (p i) (p j) z
  have := Y.symm z (p j)
  exact ⟨z, hz, by omega⟩

/-- Uniform Hausdorff closeness of the two full metric intervals. -/
theorem hausdorff (hs : X.Shortcuts Y H) (ht : X.Thin D) (hc : X.Convex H R) :
    ∃ K : ℕ,
      (∀ a b z, X.Between a b z → ∃ y, Y.Between a b y ∧ Y.d z y ≤ K) ∧
      (∀ a b y, Y.Between a b y → ∃ z, X.Between a b z ∧ Y.d y z ≤ K) := by
  obtain ⟨K, hK⟩ := hs.close ht hc
  obtain ⟨J, hJ⟩ := hs.reverse_close ht hc
  refine ⟨max K J, ?_, ?_⟩
  · intro a b z hz
    obtain ⟨p, hp, h0, hn⟩ := Y.geodesic a b
    obtain ⟨i, hi, hd⟩ := hK hp z (by rw [h0, hn]; exact hz)
    exact ⟨p i, by simpa only [h0, hn] using hp.between hi, hd.trans (le_max_left _ _)⟩
  · intro a b y hy
    obtain ⟨p, hp, h0, hn, hi⟩ := Y.geodesic_through hy
    have hle : Y.d a y ≤ Y.d a b := by unfold Between at hy; omega
    obtain ⟨z, hz, hd⟩ := hJ hp _ hle
    rw [hi] at hd
    exact ⟨z, by simpa only [h0, hn] using hz, hd.trans (le_max_right _ _)⟩

/-- Adding all coset shortcuts preserves thin triangles. -/
theorem thin (hs : X.Shortcuts Y H) (ht : X.Thin D) (hc : X.Convex H R) :
    ∃ D' : ℕ, Y.Thin D' := by
  obtain ⟨K, forward, backward⟩ := hs.hausdorff ht hc
  refine ⟨K+D+K, ?_⟩
  intro a b c x hx
  obtain ⟨z, hz, hxz⟩ := backward a b x hx
  obtain ⟨w, hw, hzw⟩ := ht a b c z hz
  have lift : ∃ y, (Y.Between a c y ∨ Y.Between c b y) ∧ Y.d w y ≤ K := by
    rcases hw with hw | hw
    · obtain ⟨y, hy, hd⟩ := forward a c w hw
      exact ⟨y, .inl hy, hd⟩
    · obtain ⟨y, hy, hd⟩ := forward c b w hw
      exact ⟨y, .inr hy, hd⟩
  obtain ⟨y, hy, hwy⟩ := lift
  have := (hs.le z w).trans hzw
  have := Y.tri x z w
  have := Y.tri x w y
  exact ⟨y, hy, by omega⟩

end Shortcuts
end K2148.Cay
