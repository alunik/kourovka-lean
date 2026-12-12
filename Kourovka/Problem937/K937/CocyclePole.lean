import K937.CocycleTrace

/-! High odd poles in an Artin–Schreier class after an invariant translation. -/

namespace K937.Pole

variable {F : DV} {H : Type} [Group H]

theorem ge_act (A : Act F H) (g : H) {z : F.K} {i : ℤ} (hz : F.Ge z i) :
    F.Ge (A.ρ g z) i := by
  rcases hz with h|h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (by rw [A.iso]; exact h)

theorem smallest_fixed [Fintype H] (A : Act F H) :
    ∃ w : F.K, w ≠ 0 ∧ (∀ g, A.ρ g w = w) ∧ 0 < F.v w ∧
      ∀ y : F.K, y ≠ 0 → (∀ g, A.ρ g y = y) → 0 < F.v y → F.v w ≤ F.v y := by
  classical
  obtain ⟨t, ht, hv⟩ := F.unif
  let x := ∏ g, A.ρ g t
  have hnt (g : H) : A.ρ g t ≠ 0 := (map_ne_zero_iff _ (A.ρ g).injective).2 ht
  have hx : x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun g _ => hnt g)
  have hi (g : H) : A.ρ g x = x := by
    dsimp only [x]
    rw [map_prod]
    simp_rw [← act_mul]
    exact Fintype.prod_bijective (fun h => g*h) (Group.mulLeft_bijective g) _ _ (fun _ => rfl)
  have hprod (s : Finset H) : F.v (∏ g ∈ s, A.ρ g t) = (s.card : ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, F.mul (hnt a) (Finset.prod_ne_zero_iff.mpr (fun i _ => hnt i)),
        A.iso, hv, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm]
  have hvx : 0 < F.v x := by
    dsimp only [x]
    rw [hprod]
    positivity
  let P (i : ℤ) := 0 < i ∧ ∃ w : F.K, w ≠ 0 ∧ (∀ g, A.ρ g w = w) ∧ F.v w = i
  obtain ⟨_, ⟨hw, w, hn, hiw, rfl⟩, hm⟩ := Int.exists_least_of_bdd (P:=P)
      ⟨0, fun _ h => h.1.le⟩ ⟨F.v x, hvx, x, hx, hi, rfl⟩
  exact ⟨w, hn, hiw, hw, fun y hn' hi' hy => hm _ ⟨hy, y, hn', hi', rfl⟩⟩

theorem wp_val {y : F.K} (hn : y ≠ 0) (hy : F.v y < 0) :
    y^2 + y ≠ 0 ∧ F.v (y^2+y) = 2 * F.v y := by
  have h : F.v (y^2) = 2 * F.v y := by rw [F.pow hn]; norm_num
  have h' := F.val_add (pow_ne_zero 2 hn) (y:=y) (Or.inr (by omega))
  exact ⟨h'.1, h'.2.trans h⟩

theorem ge_wp {y : F.K} {i : ℤ} (hy : F.Ge y i) (h : i ≤ 0) :
    F.Ge (y^2+y) (i+i) := by
  rw [sq]
  exact F.ge_add (F.ge_mul hy hy) (F.ge_mono hy (by omega))

theorem of_ge_wp {y : F.K} {i : ℤ} (hy : F.Ge (y^2+y) i) (h : i ≤ 0) :
    F.Ge y i := by
  by_cases hn : y = 0
  · exact Or.inl hn
  right
  by_contra! hh
  obtain ⟨h0,hv⟩ := wp_val hn (by omega)
  have := hy.resolve_left h0
  omega

theorem obstruction [Fintype H] (A : Act F H) (L : ℤ) (hL : 0 ≤ L) :
    ∃ t : F.K, (∀ g, A.ρ g t = t) ∧
      ∀ y : F.K, (∀ g, A.ρ g y = y) → ¬F.Ge (t + (y^2+y)) (-4*L) := by
  obtain ⟨w, hn, hi, hw, hm⟩ := smallest_fixed A
  let t := w ^ (-(4*L+1) : ℤ)
  have ht : t ≠ 0 := zpow_ne_zero _ hn
  have hvt : F.v t = -(4*L+1)*F.v w := F.zpow hn _
  have hlt : F.v t < -4*L := by nlinarith
  refine ⟨t, fun g => by dsimp [t]; rw [map_zpow₀, hi], ?_⟩
  intro y hy hh
  have h1 := F.val_add ht (F.ge_mono hh (by omega))
  rw [twice_cancel] at h1
  have ny : y ≠ 0 := by
    intro h
    simpa [h] using h1.1
  have ly : F.v y < 0 := by
    by_contra! hyp
    have h2 := ge_wp (F:=F) (y:=y) (i:=0) (Or.inr hyp) le_rfl
    have := h2.resolve_left h1.1
    omega
  have hval := (wp_val ny ly).2
  rw [h1.2] at hval
  let z := y * w ^ (2*L+1 : ℤ)
  have nz : z ≠ 0 := mul_ne_zero ny (zpow_ne_zero _ hn)
  have iz (g : H) : A.ρ g z = z := by
    dsimp only [z]
    rw [map_mul, map_zpow₀, hi, hy]
  have lz : 2 * F.v z = F.v w := by
    dsimp only [z]
    rw [F.mul ny (zpow_ne_zero _ hn), F.zpow hn]
    nlinarith
  have := hm z nz iz (by omega)
  omega

theorem no_bounded_pole [Fintype H] (A : Act F H) (e : F.K) (he : (∑ g, A.ρ g e) = 1)
    (a : F.K) (L : ℤ) (hl : 0 ≤ L) (ha : F.Ge a (-L)) (hel : F.Ge e (-L)) :
    ∃ t : F.K, (∀ g, A.ρ g t = t) ∧ ∀ u : F.K, ¬ F.Ge (a+t+(u^2+u)) (-L) := by
  obtain ⟨t, hi, hm⟩ := obstruction A L hl
  refine ⟨t, hi, ?_⟩
  intro u hu
  have htu : F.Ge (t+(u^2+u)) (-L) := by
    rw [add_assoc a] at hu
    have h := F.ge_add ha hu
    rwa [twice_cancel] at h
  have hgu (g : H) : F.Ge (A.ρ g u + u) (-L) := by
    apply of_ge_wp _ (by omega)
    rw [wp_add]
    have h := F.ge_add (ge_act A g htu) htu
    rw [map_add, hi, map_add, map_pow, add_add_add_comm, F.twice, zero_add] at h
    exact h
  let B := ∑ g, A.ρ g (e*u)
  have hsum : B+u = ∑ g, A.ρ g e * (A.ρ g u + u) := by
    dsimp only [B]
    simp_rw [map_mul, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, he, one_mul]
  have hB : F.Ge (B+u) (-L + -L) := by
    rw [hsum]
    exact F.ge_sum _ _ fun g _ => F.ge_mul (ge_act A g hel) (hgu g)
  have hBw := ge_wp hB (by omega)
  rw [wp_add, add_comm (B^2+B)] at hBw
  have bound := F.ge_add (F.ge_mono htu (show -4*L ≤ -L by omega))
    (F.ge_mono hBw (by omega))
  rw [add_assoc t, twice_cancel] at bound
  exact hm B (fun g => trace_fixed A g _) bound

theorem odd_representative (a : F.K) (L : ℤ) (hL : 0 ≤ L)
    (ha : ∀ u : F.K, ¬ F.Ge (a+(u^2+u)) (-L)) :
    ∃ u : F.K, a+(u^2+u) ≠ 0 ∧ F.v (a+(u^2+u)) < -L ∧ Odd (F.v (a+(u^2+u))) := by
  let z (u : F.K) := a + (u^2+u)
  have hz (u : F.K) : z u ≠ 0 ∧ F.v (z u) < -L :=
    ⟨fun h => ha u (Or.inl h), not_le.mp (fun h => ha u (Or.inr h))⟩
  obtain ⟨_, ⟨u, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
      (P:=fun i => ∃ u : F.K, F.v (z u) = i)
      ⟨-L, by rintro _ ⟨v, rfl⟩; exact (hz v).2.le⟩ ⟨_, 0, rfl⟩
  obtain ⟨hn, hv⟩ := hz u
  refine ⟨u, hn, hv, ?_⟩
  change Odd (F.v (z u))
  by_contra hodd
  obtain ⟨j, hj⟩ := Int.not_odd_iff_even.mp hodd
  obtain ⟨x, nx, vx⟩ := F.unif
  let v := x^j
  have nv : v ≠ 0 := zpow_ne_zero _ nx
  have vv : F.v v = j := by dsimp only [v]; rw [F.zpow nx j, vx, mul_one]
  have vv2 : F.v (v^2) = F.v (z u) := by rw [F.pow nv, vv, hj]; norm_num; ring
  have hr : F.Ge (z u + v^2) (F.v (z u)+1) :=
    (F.res hn (pow_ne_zero 2 nv) vv2.symm).imp_right (by omega)
  have h' := F.ge_add hr (y:=v) (Or.inr (by omega))
  have hzu : z (u+v) = z u + v^2 + v := by
    dsimp only [z]
    rw [wp_add]
    abel
  rw [← hzu] at h'
  have hv' := h'.resolve_left (hz (u+v)).1
  have := hm _ ⟨u+v, rfl⟩
  omega

end K937.Pole
