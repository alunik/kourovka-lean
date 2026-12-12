import K937.Basic

/-! Lifting a central extension of order two using a trace-one element. -/

namespace K937.Pole

variable {F : DV} {H E : Type} [Group H] [Group E]

theorem twice_cancel (x y : F.K) : x + (x+y) = y := by
  rw [← add_assoc, F.twice, zero_add]

theorem wp_add (x y : F.K) :
    (x+y)^2 + (x+y) = (x^2 + x) + (y^2 + y) := by
  rw [add_sq, show (2 : F.K) = 0 by simpa using CharP.cast_eq_zero F.K 2]
  ring

theorem act_mul (A : Act F H) (g h : H) (z : F.K) :
    A.ρ (g*h) z = A.ρ g (A.ρ h z) := by
  rw [map_mul]
  rfl

theorem act_one (A : Act F H) (z : F.K) : A.ρ 1 z = z := by
  rw [map_one]
  rfl

variable [Fintype H]

theorem shift_sum (g : H) (f : H → F.K) :
    (∑ h, f (g*h)) = ∑ h, f h :=
  Fintype.sum_bijective (fun h => g * h) (Group.mulLeft_bijective g) _ _ (fun _ => rfl)

theorem trace_fixed (A : Act F H) (g : H) (z : F.K) :
    A.ρ g (∑ h, A.ρ h z) = ∑ h, A.ρ h z := by
  rw [map_sum]
  simp_rw [← act_mul]
  exact shift_sum g (fun h => A.ρ h z)

theorem trace_one (A : Act F H) : ∃ w : F.K, (∑ h, A.ρ h w) = 1 := by
  classical
  have hlin : LinearIndependent F.K (fun g : H => (A.ρ g : F.K → F.K)) :=
    LinearIndependent.comp (linearIndependent_monoidHom F.K F.K)
      (fun g => (A.ρ g).toMonoidHom) (fun g h hg =>
        A.inj (by ext x; exact DFunLike.ext_iff.1 hg x))
  obtain ⟨z, hz⟩ : ∃ z : F.K, (∑ h, A.ρ h z) ≠ 0 := by
    by_contra! hh
    have aux : (∑ i : H, (1 : F.K) • (A.ρ i : F.K → F.K)) = 0 := by
      ext x
      simpa [Finset.sum_apply] using hh x
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hlin (fun _ => 1) aux 1)
  refine ⟨z / (∑ h, A.ρ h z), ?_⟩
  simp_rw [map_div₀, trace_fixed]
  rw [← Finset.sum_div, div_self hz]

open Classical in
noncomputable def delta (F : DV) (x y : E) : F.K := if x = y then 0 else 1

omit [Fintype H] in
theorem delta_add (F : DV) (p : E →* H) (hk : Nat.card p.ker = 2)
    {x y z : E} (hxy : p x = p y) (hzy : p z = p y) :
    delta F x z = delta F x y + delta F y z := by
  classical
  by_cases hx : x = y
  · subst x; simp [delta]
  by_cases hy : y = z
  · subst z; simp [delta]
  have hxz : x = z := by
    let a : p.ker := ⟨x*y⁻¹, by simp [MonoidHom.mem_ker, hxy]⟩
    let b : p.ker := ⟨z*y⁻¹, by simp [MonoidHom.mem_ker, hzy]⟩
    obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' (1 : p.ker)).mp hk
    have ha : a ≠ 1 := fun h => hx (mul_inv_eq_one.mp (congrArg Subtype.val h))
    have hb : b ≠ 1 := fun h => hy (mul_inv_eq_one.mp (congrArg Subtype.val h)).symm
    exact mul_right_cancel (show x * y⁻¹ = z * y⁻¹ from
      congrArg Subtype.val ((hu a ha).trans (hu b hb).symm))
  simp [delta, hxz, hy, Ne.symm hy]

omit [Group E] [Fintype H] in
theorem act_delta (A : Act F H) (i : H) (x y : E) :
    A.ρ i (delta F x y) = delta F x y := by
  classical
  unfold delta
  split <;> simp

theorem extension_cocycle (A : Act F H) (p : E →* H) (hp : Function.Surjective p)
    (hk : Nat.card p.ker = 2) (e : F.K) (he : (∑ h, A.ρ h e) = 1) :
    ∃ (a : F.K) (b : E → F.K),
    (∀ g h, b (g*h) = b g + A.ρ (p g) (b h)) ∧
    (∀ g, A.ρ (p g) a + a = b g ^ 2 + b g) ∧
    (∀ g, p g = 1 → b g = 0 → g = 1) := by
  classical
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  have hsec : ∀ i, p (s i) = i := hs
  let c (g : E) (i : H) := delta F (g * s i) (s (p g * i))
  have hc (g h : E) (i : H) : c (g*h) i = c g (p h * i) + c h i := by
    have d := delta_add F p hk (x:=g*h*s i) (y:=g*s (p h*i)) (z:=s (p (g*h)*i))
      (by simp [hsec, mul_assoc]) (by simp [hsec, mul_assoc])
    dsimp only [c]
    rw [d, add_comm]
    simp [delta, mul_assoc, map_mul]
  let b (g : E) := ∑ i : H, c g i * A.ρ (p g * i) e
  have hb (g h : E) : b (g*h) = b g + A.ρ (p g) (b h) := by
    have hact (i : H) : A.ρ (p g) (c h i) = c h i := act_delta A _ _ _
    dsimp only [b]
    simp_rw [hc, add_mul, map_mul p, mul_assoc (p g), Finset.sum_add_distrib]
    rw [shift_sum (p h) (fun j => c g j * A.ρ (p g * j) e)]
    rw [map_sum]
    simp_rw [map_mul (A.ρ (p g)), hact, act_mul]
  have hbker (g : E) (hg : p g = 1) : b g = delta F g 1 := by
    have hci (i : H) : c g i = delta F g 1 := by
      by_cases h : g = 1
      · simp [c, delta, h]
      · simp [c, delta, hg, h]
    dsimp only [b]
    simp_rw [hci, hg, one_mul]
    rw [← Finset.mul_sum, he, mul_one]
  let q (g : E) := b g ^ 2 + b g
  have hq (g h : E) : q (g*h) = q g + A.ρ (p g) (q h) := by
    dsimp only [q]
    rw [hb, wp_add, map_add, map_pow]
  have qlift (g : E) : q g = q (s (p g)) := by
    let k := g * (s (p g))⁻¹
    have hk1 : p k = 1 := by simp [k, hsec]
    have hk0 : q k = 0 := by
      dsimp only [q]
      rw [hbker k hk1]
      unfold delta
      split <;> simp
    have a := hq k (s (p g))
    rw [hk0, hk1, act_one, zero_add] at a
    simpa [k] using a
  let a := ∑ i, q (s i) * A.ρ i e
  refine ⟨a, b, hb, ?_, ?_⟩
  · intro g
    have cq (i : H) : A.ρ (p g) (q (s i)) = q g + q (s (p g * i)) := by
      have h := qlift (g * s i)
      rw [hq, map_mul, hsec] at h
      rw [← h, twice_cancel]
    have hga : A.ρ (p g) a = q g + a := by
      dsimp only [a]
      rw [map_sum]
      simp_rw [map_mul, cq, ← act_mul, add_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          shift_sum (p g) (fun j => A.ρ j e), he, mul_one,
          shift_sum (p g) (fun j => q (s j) * A.ρ j e)]
    rw [hga, add_assoc, F.twice, add_zero]
  · intro g hg hbg
    by_contra hn
    simp [hbker g hg, delta, hn] at hbg

end K937.Pole
