import K1618.Target

/-! Uniqueness of proper relatively convex normal subgroups containing a generator. -/
namespace K1618.MaxQuot

variable {G : Type} [Group G]

theorem generated_quotient {Y : Type} [Group Y] {h t : G}
    (hg : Subgroup.closure {h,t} = ⊤) (f : G →* Y) (hf : Function.Surjective f) :
    Subgroup.closure {f h, f t} = ⊤ := by
  rw [← Set.image_pair, ← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective _ hf]

private theorem cyclic_mod {h t : G} (hg : Subgroup.closure {h,t} = ⊤)
    (K : Subgroup G) [K.Normal] (hh : h ∈ K) (x : G) :
    ∃ i : ℤ, x⁻¹ * t^i ∈ K := by
  let q := QuotientGroup.mk' K
  have hq : q h = 1 := (QuotientGroup.eq_one_iff h).mpr hh
  have hc : Subgroup.closure {q h, q t} = ⊤ :=
    generated_quotient hg q (QuotientGroup.mk'_surjective K)
  have hle : Subgroup.closure {q h, q t} ≤ Subgroup.zpowers (q t) := by
    apply (Subgroup.closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    rw [hq]
    exact ⟨Subgroup.one_mem _, Subgroup.mem_zpowers _⟩
  rw [hc] at hle
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_top (q x)))
  refine ⟨k, QuotientGroup.eq.mp ?_⟩
  change q x = q (t ^ k)
  rw [map_zpow, hk]

private theorem convex_root [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    {L : Subgroup G} (hc : Set.OrdConnected (L : Set G)) {x : G} (k : ℕ)
    (hx : x^(k+1) ∈ L) : x ∈ L := by
  rcases le_total 1 x with h|h
  · apply hc.out L.one_mem hx
    exact ⟨h, by simpa using (pow_le_pow_right' h (Nat.succ_le_succ (Nat.zero_le k)))⟩
  · apply hc.out hx L.one_mem
    refine ⟨?_,h⟩
    rw [pow_succ]
    simpa using (mul_le_mul_left (pow_le_one' h k) x)

theorem eq_normalClosure {h t : G} (hg : Subgroup.closure {h,t} = ⊤)
    (L : Subgroup G) [L.Normal] (hp : L ≠ ⊤) (hc : RelConvex L) (hh : h ∈ L) :
    L = Subgroup.normalClosure {h} := by
  obtain ⟨o,hl,hr,hc⟩ := hc
  let K := Subgroup.normalClosure {h}
  have hK : h ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton h)
  have hle : K ≤ L := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hh)
  have ht : t ∉ L := by
    intro ht
    have h : Subgroup.closure {h,t} ≤ L :=
      (Subgroup.closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hh,ht⟩)
    exact hp (top_unique (hg ▸ h))
  apply le_antisymm _ hle
  intro x hx
  obtain ⟨i,hi⟩ := cyclic_mod hg K hK x
  have hiL : t^i ∈ L := by simpa using L.mul_mem hx (hle hi)
  have hi0 : i = 0 := by
    cases i with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
        change t ^ ((k + 1 : ℕ) : ℤ) ∈ L at hiL
        rw [zpow_natCast] at hiL
        exact (ht (convex_root hc k hiL)).elim
    | negSucc k =>
      rw [zpow_negSucc] at hiL
      exact (ht (convex_root hc k (by simpa using L.inv_mem hiL))).elim
  rw [hi0, zpow_zero, mul_one] at hi
  simpa using K.inv_mem hi

end K1618.MaxQuot
