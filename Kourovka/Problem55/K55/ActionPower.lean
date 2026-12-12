import Mathlib

/-!
A family of automorphisms of a finitely generated abelian group in which
every member has iterated square roots has bounded exponent.  We use
one finite quotient to control torsion and lift congruences modulo 2.
-/

noncomputable section

namespace K55

namespace PowerReduction

variable (B : Type) [CommGroup B] [Group.FG B]

/-- A common power acts as the identity modulo `n`th powers. -/
theorem power_mod (n : ℕ) (hn : n ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ (g : MulAut B) (x : B), ∃ y : B, (g ^ d) x = x * y ^ n := by
  classical
  let N := (powMonoidHom (α := B) n).range
  have hN : N.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg B hn
  have hfin : Finite (B ⧸ N) := Subgroup.finiteIndex_iff_finite_quotient.mp hN
  let d := Nat.card (Equiv.Perm (B ⧸ N))
  refine ⟨d, Nat.card_pos, ?_⟩
  intro g x
  have he : N.map g = N := by
    apply Subgroup.ext
    intro z
    constructor
    · rintro ⟨a, ⟨u, rfl⟩, rfl⟩
      exact ⟨g u, (map_pow g u n).symm⟩
    · rintro ⟨u, rfl⟩
      refine ⟨(g.symm u) ^ n, ⟨g.symm u, rfl⟩, ?_⟩
      change g ((g.symm u) ^ n) = u ^ n
      rw [map_pow, g.apply_symm_apply]
  let p : Equiv.Perm (B ⧸ N) := (QuotientGroup.congr N N g he).toEquiv
  have hi (k : ℕ) : (p ^ k) (QuotientGroup.mk' N x) = QuotientGroup.mk' N ((g ^ k) x) := by
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih]
      rfl
  have hq := hi d
  rw [show p ^ d = 1 from pow_card_eq_one'] at hq
  have hm : (g ^ d) x / x ∈ N := QuotientGroup.eq_iff_div_mem.mp hq.symm
  obtain ⟨y, hy⟩ := hm
  exact ⟨y, div_eq_iff_eq_mul'.mp hy.symm⟩

/-- The `2`-power congruences detect the free part. An extra congruence
of fixed modulus detects the finite part. -/
theorem separating_modulus :
    ∃ n : ℕ, 0 < n ∧ ∀ z : B, (∃ y : B, z = y ^ (2*n)) →
      (∀ k : ℕ, ∃ y : B, z = y ^ (2^k)) → z = 1 := by
  classical
  obtain ⟨ι, J, iι, iJ, p, hp, e, ⟨E⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod B
  have hnz (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let F := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  let n := Nat.card F
  refine ⟨n, Nat.card_pos, ?_⟩
  intro z hn h2
  apply E.injective
  rw [map_one]
  apply Prod.ext
  · funext i
    let a : ℤ := ((E z).1 i).toAdd
    obtain ⟨y, hy⟩ := h2 a.natAbs
    have hd : (↑(2 ^ a.natAbs : ℕ) : ℤ) ∣ a := by
      refine ⟨((E y).1 i).toAdd, ?_⟩
      have ht := congrArg (fun t : B => ((E t).1 i).toAdd) hy
      simpa only [map_pow, Prod.pow_fst, Pi.pow_apply, toAdd_pow, nsmul_eq_mul]
        using ht
    have ha : a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      simpa using a.natAbs.lt_two_pow_self)
    exact congrArg Multiplicative.ofAdd ha
  · obtain ⟨y, rfl⟩ := hn
    rw [map_pow, Prod.pow_snd, pow_mul]
    exact pow_card_eq_one'

end PowerReduction

/-- No group structure on the indexing set is required. -/
theorem aut_bounded_of_squares {B : Type} [CommGroup B] [Group.FG B] {A : Type}
    (ρ : A → MulAut B) (hs : ∀ a, ∃ b, ρ a = (ρ b) ^ 2) :
    ∃ d : ℕ, 0 < d ∧ ∀ a, ρ a ^ d = 1 := by
  obtain ⟨n, hn, hsep⟩ := PowerReduction.separating_modulus B
  obtain ⟨d, hd, hmod⟩ := PowerReduction.power_mod B (2*n) (by omega)
  let g : A → MulAut B := fun a => ρ a ^ d
  have htwo (a : A) (x : B) : ∃ y : B, g a x = x * y ^ 2 := by
    obtain ⟨y, hy⟩ := hmod (ρ a) x
    exact ⟨y ^ n, by rw [← pow_mul']; exact hy⟩
  have hlift (k : ℕ) (a : A) (x : B) : ∃ y : B, g a x = x * y ^ (2^k) := by
    induction k generalizing a x with
    | zero => exact ⟨g a x / x, by rw [pow_zero, pow_one, mul_div_cancel]⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := hs a
      have hab : g a = g b * g b := by
        change ρ a ^ d = ρ b ^ d * ρ b ^ d
        rw [hb, ← pow_mul, Nat.mul_comm, pow_mul, pow_two]
      obtain ⟨z, hz⟩ := ih b x
      obtain ⟨w, hw⟩ := htwo b z
      refine ⟨z * w, ?_⟩
      rw [hab, MulAut.mul_apply, hz, map_mul, map_pow, hz, hw, mul_assoc, ← mul_pow,
        pow_succ (2 : ℕ) k, pow_mul', mul_pow z w, pow_two z, mul_assoc]
  refine ⟨d, hd, ?_⟩
  intro a
  apply MulEquiv.ext
  intro x
  change g a x = x
  apply div_eq_one.mp
  refine hsep _ ?_ ?_
  · obtain ⟨y, hy⟩ := hmod (ρ a) x
    exact ⟨y, div_eq_iff_eq_mul'.mpr hy⟩
  · intro k
    obtain ⟨y, hy⟩ := hlift k a x
    exact ⟨y, div_eq_iff_eq_mul'.mpr hy⟩

end K55
