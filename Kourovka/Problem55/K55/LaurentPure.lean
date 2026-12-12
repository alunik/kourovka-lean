import K55.ActionPower
import K55.LaurentDiff

namespace K55.Laurent

private theorem torsion_modulus (U : Type) [CommGroup U] [Group.FG U] :
    ∃ n : ℕ, 0 < n ∧ ∀ x : U, IsOfFinOrder x → x ^ n = 1 := by
  classical
  obtain ⟨ι, J, iι, iJ, p, hp, e, ⟨E⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod U
  have hnz (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let F := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  let n := Nat.card F
  refine ⟨n, Nat.card_pos, ?_⟩
  intro x hx
  apply E.injective
  rw [map_pow, map_one]
  apply Prod.ext
  · rw [Prod.pow_fst, Prod.fst_one]
    obtain ⟨k, hk, h⟩ := hx.exists_pow_eq_one
    have he : (E x).1 = 1 := by
      funext i
      have hw := congrArg (fun t : U => ((E t).1 i).toAdd) h
      have hz : (k : ℤ) * ((E x).1 i).toAdd = 0 := by
        simpa only [map_pow, Prod.pow_fst, Pi.pow_apply, toAdd_pow, nsmul_eq_mul,
          map_one, Prod.fst_one, Pi.one_apply, toAdd_one] using hw
      exact congrArg Multiplicative.ofAdd
        ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hk.ne'))
    rw [he, one_pow]
  · rw [Prod.pow_snd]
    exact pow_card_eq_one'

/-- One exponent makes the fixed subgroup of every further power pure. -/
theorem uniform_pure (U : Type) [CommGroup U] [Group.FG U] :
    ∃ d : ℕ, 0 < d ∧ ∀ (g : MulAut U) (k : ℕ) (u : U),
      IsOfFinOrder ((g ^ (d * k)) u / u) → (g ^ (d * k)) u = u := by
  obtain ⟨n, hn, ht⟩ := torsion_modulus U
  obtain ⟨d, hd, h⟩ := PowerReduction.power_mod U n hn.ne'
  refine ⟨d, hd, ?_⟩
  intro g k u
  rw [pow_mul']
  obtain ⟨x, hx⟩ := h (g ^ k) u
  rw [hx, mul_div_cancel_left]
  intro hf
  obtain ⟨j, hj, hjx⟩ := hf.exists_pow_eq_one
  have ht' : IsOfFinOrder x :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n * j, mul_pos hn hj, by rw [pow_mul, hjx]⟩
  rw [ht x ht', mul_one]

end K55.Laurent
