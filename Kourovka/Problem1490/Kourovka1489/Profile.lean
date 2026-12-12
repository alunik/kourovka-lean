import Kourovka1489.HallArithmetic
import Kourovka1489.PrefixFusion

/-! Apply the elementary arithmetic to all successive lower central quotients. -/
namespace Kourovka1489
universe u

/-- The form of Hall's arithmetic theorem used for the quotient groups. -/
def HallLaw : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (G : Type u) [Group G] [Finite G] (m : ℕ),
    Nat.card G = p^m → ∃ a, Nat.card (ConjClasses G) = Hall.count p m a

variable (G : Type u) [Group G] [Finite G] {p m : ℕ}

noncomputable def level (p i : ℕ) := weight G p 0 - weight G p i

theorem level_succ (p i : ℕ) :
    level G p (i+1) = level G p i + width G p i := by
  unfold level width
  have h1 := weight_anti G p (Nat.le_succ i)
  change weight G p (i+1) ≤ weight G p i at h1
  have h2 := weight_anti G p (Nat.zero_le i)
  omega

theorem prefix_card (hp : p.Prime) (hG : IsPGroup p G) (i : ℕ) :
    Nat.card («prefix» G i) = p ^ level G p i := by
  have h0 := gamma_card G hp hG 0
  have h : Nat.card G = p ^ weight G p 0 := by
    simpa only [gamma, Subgroup.lowerCentralSeries_zero, Subgroup.card_top] using h0
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (gamma G i)
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := gamma G i))
  change Nat.card (G ⧸ gamma G i) * _ = _
  rw [← he, h, gamma_card G hp hG i, ← pow_add, level,
    Nat.sub_add_cancel (weight_anti G p (Nat.zero_le i))]

/-- A simultaneous choice of Hall parameters on all the quotients. -/
def Profile (p : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, Nat.card (ConjClasses («prefix» G i)) = Hall.count p (level G p i) (f i)

theorem profile_exists (law : HallLaw.{u}) (hp : p.Prime) (hG : IsPGroup p G) :
    ∃ f, Profile G p f := by
  choose f hf using fun i => law p hp («prefix» G i) _ (prefix_card G hp hG i)
  exact ⟨f,hf⟩

variable {f : ℕ → ℕ}

theorem profile_step (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f) (i : ℕ) :
    Hall.count p (level G p i) (f i) + p ^ width G p i ≤
      Hall.count p (level G p i + width G p i) (f (i+1)) + 1 := by
  have h := prefix_class_step G hp hG i
  rw [hf i, hf (i+1), level_succ] at h
  omega

theorem profile_mono (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f) : Monotone f :=
  monotone_nat_of_le_succ (fun i => Hall.monotone hp.two_le (profile_step G hp hG hf i))

theorem width_le_two (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    {i : ℕ} (he : f (i+1) = f i) : width G p i ≤ 2 := by
  have h := profile_step G hp hG hf i
  rw [he] at h
  exact Hall.free_width hp.two_le h

theorem free_double (hp : p.Prime) (hf : Profile G p f)
    {i : ℕ} (he : f (i+1) = f i) (hw : width G p i = 2) :
    Nat.card (ConjClasses («prefix» G (i+1))) =
      Nat.card (ConjClasses («prefix» G i)) + p ^ width G p i - 1 := by
  rw [hf (i+1), hf i, he, level_succ, hw]
  have := Hall.two (m:=level G p i) (a:=f i) hp.two_le
  omega

theorem free_odd (hp : p.Prime) (hf : Profile G p f)
    {i : ℕ} (he : f (i+1) = f i) (hw : width G p i = 1) (heven : level G p i % 2 = 0) :
    Nat.card (ConjClasses («prefix» G (i+1))) =
      Nat.card (ConjClasses («prefix» G i)) + p ^ width G p i - 1 := by
  rw [hf (i+1), hf i, he, level_succ, hw, pow_one]
  have := Hall.one_even (a:=f i) hp.two_le heven
  omega

theorem profile_last (hp : p.Prime) (hm : Nat.card G = p ^ m) (hf : Profile G p f)
    {a : ℕ} (hk : Nat.card (ConjClasses G) = Hall.count p m a) :
    f (Group.nilpotencyClass G) = a := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := (IsPGroup.of_card hm).isNilpotent
  have h := hf (Group.nilpotencyClass G)
  have hb : gamma G (Group.nilpotencyClass G) = ⊥ :=
    Subgroup.lowerCentralSeries_nilpotencyClass
  have hl : level G p (Group.nilpotencyClass G) = m := by
    simp only [level, weight, hb, Subgroup.card_bot, Nat.log_one_right, Nat.sub_zero]
    simp only [gamma, Subgroup.lowerCentralSeries_zero, Subgroup.card_top, hm, Nat.log_pow hp.one_lt]
  have hc : Nat.card (ConjClasses («prefix» G (Group.nilpotencyClass G))) =
      Nat.card (ConjClasses G) := by
    apply Nat.le_antisymm (prefix_class_le G _)
    let e := (QuotientGroup.quotientMulEquivOfEq hb).trans QuotientGroup.quotientBot
    exact Nat.card_le_card_of_surjective (ConjClasses.map e.toMonoidHom)
      (ConjClasses.map_surjective e.surjective)
  rw [hc, hk, hl] at h
  have hp2 : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  have ht := hp.two_le
  apply Nat.le_antisymm
  · by_contra! hlt
    have := Hall.abundant_succ (m:=m) hp.two_le hlt
    omega
  · by_contra! hlt
    have := Hall.abundant_succ (m:=m) hp.two_le hlt
    omega

end Kourovka1489
