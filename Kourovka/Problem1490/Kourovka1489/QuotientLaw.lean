import Kourovka1489.Hall

/-! # Hall abundance cannot increase on passing to an arbitrary quotient -/
namespace Kourovka1489
universe u
variable {p m n a b : ℕ}

theorem abundance_of_surjective (hp : p.Prime) {G H : Type u} [Group G] [Group H]
    [Finite G] [Finite H] (φ : G →* H) (hs : Function.Surjective φ)
    (hg : Nat.card G = p^m) (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hh : Nat.card H = p^n) (hl : Nat.card (ConjClasses H) = Hall.count p n b) :
    b ≤ a := by
  let : Fact p.Prime := ⟨hp⟩
  induction m using Nat.strong_induction_on generalizing G a with
  | h m ih =>
    by_cases ht : φ.ker = ⊥
    · let e := Equiv.ofBijective φ ⟨φ.ker_eq_bot_iff.mp ht,hs⟩
      have he : m = n := Nat.pow_right_injective hp.two_le
        (hg.symm.trans ((Nat.card_congr e).trans hh))
      subst m
      have hk' : Nat.card (ConjClasses H) ≤ Nat.card (ConjClasses G) :=
        Nat.card_le_card_of_surjective _ (ConjClasses.map_surjective hs)
      rw [hl,hk] at hk'
      exact Hall.monotone (p:=p) (m:=n) (d:=0) hp.two_le (by simp [hk'])
    let : Group.IsNilpotent G := (IsPGroup.of_card hg).isNilpotent
    let C := φ.ker ⊓ Subgroup.center G
    have hC : C ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal ht
    have hc : C ≤ Subgroup.center G := inf_le_right
    have hd : C ≤ φ.ker := inf_le_left
    let : C.Normal := Subgroup.normal_of_le_center hc
    obtain ⟨d, hd'⟩ := ((IsPGroup.of_card hg).to_subgroup C).exists_card_eq
    obtain ⟨q,hq⟩ := ((IsPGroup.of_card hg).to_quotient C).exists_card_eq
    have hm := C.card_eq_card_quotient_mul_card_subgroup
    rw [hg,hq,hd',← pow_add] at hm
    have he : m = q+d := Nat.pow_right_injective hp.two_le hm
    have hlt : q < m := by
      have hn : d ≠ 0 := by
        intro hd0
        have := Subgroup.card_lt_of_lt (bot_lt_iff_ne_bot.mpr hC)
        rw [Subgroup.card_bot,hd',hd0,pow_zero] at this
        omega
      omega
    obtain ⟨c,hk'⟩ := hall_law p hp _ q hq
    have hle := Fusion.class_count_ge C hc
    rw [hk',hk,hd',he] at hle
    have hca : c ≤ a := Hall.monotone (m:=q) (d:=d) hp.two_le (by omega)
    have hs' := QuotientGroup.lift_surjective_of_surjective C φ hs hd
    exact (ih q hlt _ hs' hq hk').trans hca

theorem quotient_abundance (hp : p.Prime) {G : Type u} [Group G] [Finite G]
    (hg : Nat.card G = p^m) (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (N : Subgroup G) [N.Normal] :
    ∃ n b : ℕ, b ≤ a ∧ Nat.card (G ⧸ N) = p^n ∧
      Nat.card (ConjClasses (G ⧸ N)) = Hall.count p n b := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := ((IsPGroup.of_card hg).to_quotient N).exists_card_eq
  obtain ⟨b,hb⟩ := hall_law p hp _ n hn
  exact ⟨n,b,abundance_of_surjective hp _ (QuotientGroup.mk'_surjective N) hg hk hn hb,hn,hb⟩

end Kourovka1489
