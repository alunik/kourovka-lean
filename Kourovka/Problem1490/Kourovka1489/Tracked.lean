import Kourovka1489.RunFusion
import Kourovka1489.PolynomialOrder

/-! The first N wide factors and the corresponding quotients. -/
namespace Kourovka1489
open Finset
universe u
variable (G : Type u) [Group G] [Finite G] {p i j t a : ℕ} {f : ℕ → ℕ}

noncomputable def wideBefore (p t : ℕ) : Finset ℕ :=
  (range t).filter (fun i => 2 ≤ width G p i)

theorem level_mono (p : ℕ) : Monotone (level G p) :=
  monotone_nat_of_le_succ fun i => by rw [level_succ]; omega

theorem prefix_class (hp : p.Prime) (hG : IsPGroup p G) (ht : t ≤ Group.nilpotencyClass G) :
    Group.nilpotencyClass («prefix» G t) = t := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent («prefix» G t) := (hG.to_quotient (gamma G t)).isNilpotent
  let : Group.IsNilpotent G := hG.isNilpotent
  apply le_antisymm (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (RunCount.prefix_gamma_bot G t))
  by_contra! hc
  let c := Group.nilpotencyClass («prefix» G t)
  have hb : gamma («prefix» G t) c = ⊥ := Subgroup.lowerCentralSeries_nilpotencyClass
  unfold «prefix» at hb
  rw [← JZSection.quotient_gamma, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hb
  exact (gamma_lt G (hc.trans_le ht)).not_ge
    (hb.trans (Subgroup.lowerCentralSeries_antitone _ hc))

theorem prefix_width (hp : p.Prime) (hG : IsPGroup p G) (hi : i < t) :
    width («prefix» G t) p i = width G p i := by
  have h₁ := level_mono G p (show i+1 ≤ t from hi)
  rw [level_succ] at h₁
  unfold width weight
  rw [RunCount.prefix_gamma_card G hp hG hi.le, RunCount.prefix_gamma_card G hp hG hi,
    Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt, level_succ]
  change level G p t - level G p i - (level G p t - (level G p i + width G p i)) = width G p i
  omega

theorem prefix_wide (hp : p.Prime) (hG : IsPGroup p G) (ht : t ≤ Group.nilpotencyClass G) :
    wide («prefix» G t) p = wideBefore G p t := by
  unfold wide wideBefore
  rw [prefix_class G hp hG ht]
  exact filter_congr fun i hi => by rw [prefix_width G hp hG (mem_range.mp hi)]

theorem tracked_level (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a) (ht : t ≤ Group.nilpotencyClass G) :
    level G p t ≤ t + ((wideBefore G p t).card + a) := by
  have hQ := hG.to_quotient (gamma G t)
  obtain ⟨g,hg⟩ := exists_profile («prefix» G t) hp hQ
  have hcard := prefix_card G hp hG t
  have he := profile_last _ hp hcard hg (hf t)
  have h := coclass_le_wide_add_abundance _ hp hcard hg he
  rw [prefix_class G hp hG ht, prefix_wide G hp hG ht] at h
  have := profile_mono G hp hG hf ht
  omega

theorem tracked_count (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a) (ht : t ≤ Group.nilpotencyClass G)
    {C : ℕ} (hlevel : level G p t ≤ C*p) :
    Nat.card (ConjClasses («prefix» G t)) ≤ (C+a+1)*p^3 := by
  have ha : f t ≤ a := (profile_mono G hp hG hf ht).trans_eq hend
  have hh := JZ.hall_upper hp.two_le (level G p t) (f t)
  have h1 := Nat.mul_le_mul hlevel (Nat.sub_le (p^2) 1)
  have h2 := Nat.mul_le_mul_right (p^3) (Nat.mul_le_mul_left 2 ha)
  have h3 : p ≤ p^3 := le_self_pow₀ hp.one_lt.le (by decide)
  rw [hf t]
  linarith [Nat.zero_le (C*p^3)]

omit [Finite G] in
theorem wideBefore_mono (p : ℕ) : Monotone (wideBefore G p) := by
  intro i j hij
  exact filter_subset_filter _ (range_mono hij)

omit [Finite G] in
theorem wideBefore_succ (hp : 2 ≤ width G p i) :
    (wideBefore G p (i+1)).card = (wideBefore G p i).card+1 := by
  unfold wideBefore
  simp [range_add_one, filter_insert, hp]

end Kourovka1489
