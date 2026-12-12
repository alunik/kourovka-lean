import Roman.Basic
import Roman.OrbitAP

/-! A nontrivial translation along a cyclic subgroup creates a rational
quadratic graph, which cannot contain a three-term progression. -/

open scoped Pointwise

namespace Roman.Orbit

variable {G : Type*} [Group G] {b c u : G}

private def F (b u : G) (n : ℕ) : G := (b*u)^n * (u^n)⁻¹

private theorem F_succ (b u : G) (n : ℕ) :
    F b u (n+1) = b * MulAut.conj u (F b u n) := by
  simp only [F, pow_succ', MulAut.conj_apply, mul_inv_rev, mul_assoc]

private theorem F_conj (hb : MulAut.conj u b = b*c) (hc : MulAut.conj u c = c)
    (hbc : Commute b c) (n : ℕ) :
    MulAut.conj u (F b u n) = F b u n * c^n := by
  have hu : Commute u c := mul_inv_eq_iff_eq_mul.mp hc
  have huu : MulAut.conj u u = u := by simp [MulAut.conj_apply]
  have hbu : Commute (b*u) c := hbc.mul_left hu
  have heu : MulAut.conj u (b*u) = b*u*c := by
    rw [map_mul, hb, huu, mul_assoc, ← hu.eq, mul_assoc]
  rw [F, map_mul, map_pow, heu, hbu.mul_pow, map_inv, map_pow, huu,
    mul_assoc, (hu.pow_left n).inv_left.symm.pow_left n |>.eq, mul_assoc]

private theorem F_add (hb : MulAut.conj u b = b*c) (hc : MulAut.conj u c = c)
    (hbc : Commute b c) (m n : ℕ) :
    F b u (m+n) = F b u m * F b u n * c^(m*n) := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    rw [Nat.succ_add, F_succ, ih, map_mul, map_mul, map_pow, hc, F_conj hb hc hbc n,
      F_succ, Nat.succ_mul, Nat.add_comm (m*n) n, pow_add]
    simp only [mul_assoc]

private theorem F_unique (hb : MulAut.conj u b = b*c) (hc : MulAut.conj u c = c)
    (hbc : Commute b c) (hi : Function.Injective (fun n : ℕ => c^n)) :
    Function.Injective (F b u) := by
  intro m n he
  have hh := congrArg (MulAut.conj u) he
  rw [F_conj hb hc hbc, F_conj hb hc hbc, he] at hh
  exact hi (mul_left_cancel hh)

private theorem indices_eq {i j k : ℕ} (h1 : i+k = j+j) (h2 : i*k = j*j) : i = j := by
  have s1 : (i:ℤ) + k = j + j := by exact_mod_cast h1
  have s2 : (i:ℤ) * k = j * (j:ℤ) := by exact_mod_cast h2
  have e : ((i : ℤ)-j)^2 = 0 := by
    linear_combination (i:ℤ) * s1 - s2
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp e)

theorem quadratic (ic : IC G) (B : Subgroup G)
    (hab : IsMulCommutative B) (hfg : B.FG)
    (hbB : b ∈ B) (hcB : c ∈ B)
    (hsep : ∀ i : ℤ, u^i ∈ B → i = 0)
    (hb : MulAut.conj u b = b*c) (hc : MulAut.conj u c = c)
    (hi : Function.Injective (fun n : ℕ => c^n)) : False := by
  have hbc : Commute b c := setLike_mul_comm hbB hcB
  have hF := F_conj hb hc hbc
  have hf : ∀ n, F b u n ∈ B := by
    intro n
    induction n with
    | zero => simp [F]
    | succ n ih =>
      rw [F_succ, hF]
      exact B.mul_mem hbB (B.mul_mem ih (B.pow_mem hcB _))
  have hr : RatSet (Set.range (F b u)) := by
    have he : Set.range (F b u) =
        ((Set.range fun n : ℕ => (b*u)^n) * (Set.range fun n : ℕ => (u⁻¹)^n)) ∩ (B : Set G) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨n, rfl⟩
        exact ⟨⟨_, ⟨n, rfl⟩, _, ⟨n, inv_pow u n⟩, rfl⟩, hf n⟩
      · rintro x ⟨⟨_, ⟨n, rfl⟩, _, ⟨m, rfl⟩, rfl⟩, hx⟩
        change (b*u)^n * (u⁻¹)^m ∈ B at hx
        have hn : u^((n : ℤ)-m) ∈ B := by
          have hy := B.mul_mem (B.inv_mem (hf n)) hx
          simp only [F, inv_pow, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at hy
          simpa only [zpow_sub, zpow_natCast] using hy
        have hnm : n = m := by have := hsep _ hn; omega
        subst m
        exact ⟨n, by change F b u n = (b*u)^n * (u⁻¹)^n; rw [F, inv_pow]⟩
    rw [he]
    exact ic ((RatSet.powers _).mul (RatSet.powers _)) (RatSet.subgroup hfg)
  have hs : Set.range (F b u) ⊆ B := by rintro _ ⟨n, rfl⟩; exact hf n
  obtain ⟨x, d, hd, hP⟩ := rat_ap hr
    (Set.infinite_range_of_injective (F_unique hb hc hbc hi))
    (fun _ hx _ hy => setLike_mul_comm (hs hx) (hs hy))
  obtain ⟨i, hx⟩ := (show x ∈ Set.range (F b u) by simpa using hP 0)
  obtain ⟨j, hy⟩ := (show x*d ∈ Set.range (F b u) by simpa using hP 1)
  obtain ⟨k, hz⟩ := hP 2
  have hxd : Commute x d := by
    have hxB : x ∈ B := hx ▸ hf i
    have hyB : x*d ∈ B := hy ▸ hf j
    exact setLike_mul_comm hxB ((B.mul_mem_cancel_left hxB).mp hyB)
  have he : F b u i * F b u k = F b u j * F b u j := by
    rw [hx, hy, hz, pow_two, ← mul_assoc x x (d*d), hxd.mul_mul_mul_comm]
  have h1 : i+k = j+j := by
    have h' := congrArg (MulAut.conj u) he
    have step (m n : ℕ) : MulAut.conj u (F b u m * F b u n) =
        F b u m * F b u n * c^(m+n) := by
      have hcm : Commute (c^m) (F b u n) := setLike_mul_comm (B.pow_mem hcB _) (hf n)
      rw [map_mul, hF, hF, pow_add, hcm.mul_mul_mul_comm]
    rw [step, step, he] at h'
    exact hi (mul_left_cancel h')
  have h2 : i*k = j*j := by
    have eq := F_add hb hc hbc i k
    rw [h1, F_add hb hc hbc j j, he] at eq
    exact hi (mul_left_cancel eq.symm)
  have hij := indices_eq h1 h2
  subst j
  have hd0 : d^0 = d^1 := by
    apply mul_left_cancel (a := x)
    simpa only [pow_zero, pow_one, mul_one] using hx.symm.trans hy
  exact Nat.zero_ne_one (hd hd0)

end Roman.Orbit
