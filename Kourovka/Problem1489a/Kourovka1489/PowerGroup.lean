import Kourovka1489.Power
import Kourovka1489.Series

/-!
The half-length section of a finite p-group and its conjugation operators.
The lower central series starts at gamma G 0 = G, so gamma G 2 is γ₃.
-/

namespace Kourovka1489.Power

open scoped commutatorElement IsMulCommutative
open Subgroup

variable {G : Type*} [Group G] {p : ℕ}

/-- The three subgroups lemma modulo a normal subgroup. -/
theorem rotate_le {H K L N : Subgroup G} [N.Normal]
    (h₁ : ⁅⁅K, L⁆, H⁆ ≤ N) (h₂ : ⁅⁅L, H⁆, K⁆ ≤ N) : ⁅⁅H, K⁆, L⁆ ≤ N := by
  have h (D : Subgroup G) : D ≤ N ↔ D.map (QuotientGroup.mk' N) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [h, Subgroup.map_commutator, Subgroup.map_commutator] at h₁ h₂ ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h₁ h₂

/-- The commutator of two lower central terms has at least the sum of
their degrees, accounting for zero-based indexing. -/
theorem gamma_comm (G : Type*) [Group G] (a b : ℕ) :
    ⁅gamma G a, gamma G b⁆ ≤ gamma G (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    exact Subgroup.commutator_comm_le _ _
  | succ a ih =>
    change ⁅⁅gamma G a, (⊤ : Subgroup G)⁆, gamma G b⁆ ≤ gamma G (a + 1 + b + 1)
    apply rotate_le
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G) (gamma G b),
        Subgroup.commutator_comm _ (gamma G a)]
      rw [show a + 1 + b + 1 = a + (b + 1) + 1 by omega]
      exact ih (b + 1)
    · rw [Subgroup.commutator_comm (gamma G b) (gamma G a)]
      rw [show a + 1 + b + 1 = a + b + 1 + 1 by omega]
      exact Subgroup.commutator_mono_left (ih b)

section Actions

variable (A : Subgroup G) [A.Normal] [IsMulCommutative A]

/-- Conjugation on a normal abelian subgroup, written additively. -/
def conjugation (g : G) : AddMonoid.End (Additive A) :=
  MonoidHom.toAdditive (MulAut.conjNormal (H := A) g).toMonoidHom

def difference (g : G) : AddMonoid.End (Additive A) := conjugation A g - 1

theorem difference_val (g : G) (v : Additive A) :
    ((difference A g v).toMul : G) = ⁅g, (v.toMul : G)⁆ := by
  change (((MulAut.conjNormal (H := A) g v.toMul / v.toMul : A)) : G) = _
  rw [Subgroup.coe_div, div_eq_mul_inv, MulAut.conjNormal_apply]
  rfl

omit [IsMulCommutative A] in
theorem conjugation_pow (g : G) (n : ℕ) :
    (conjugation A g) ^ n = conjugation A (g ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    unfold conjugation
    rw [map_one]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    unfold conjugation
    rw [map_mul]
    rfl

theorem difference_order (g : G) (n : ℕ) (hg : g ^ n ∈ Subgroup.centralizer (A : Set G)) :
    (1 + difference A g) ^ n = 1 := by
  have he : 1 + difference A g = conjugation A g := by unfold difference; abel
  rw [he, conjugation_pow]
  apply AddMonoid.End.ext
  intro v
  change Additive.ofMul (MulAut.conjNormal (H := A) (g ^ n) v.toMul) = Additive.ofMul v.toMul
  apply congrArg Additive.ofMul
  apply Subtype.ext
  rw [MulAut.conjNormal_apply, ← Subgroup.mem_centralizer_iff.mp hg _ v.toMul.property,
    mul_inv_cancel_right]

theorem card_difference_ker [Finite G] (g : G) :
    Nat.card (ker (difference A g)) ≤
      Nat.card (A ⊓ Subgroup.centralizer ({g} : Set G) : Subgroup G) := by
  let f : ker (difference A g) → (A ⊓ Subgroup.centralizer ({g} : Set G) : Subgroup G) :=
    fun v => ⟨(v.val.toMul : G), v.val.toMul.property,
      Subgroup.mem_centralizer_iff_commutator_eq_one.mpr (by
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        rw [← difference_val A g v.val]
        have hv : difference A g v.val = 0 := v.property
        rw [hv]
        rfl)⟩
  apply Nat.card_le_card_of_injective f
  intro v w h
  apply Subtype.ext
  apply Additive.toMul.injective
  have he := congrArg Subtype.val h
  exact Subtype.ext he

end Actions

section LowerCentral

variable (G : Type*) [Group G] [Group.IsNilpotent G] (l : ℕ)
  [IsMulCommutative (gamma G l)]

/-- The lower central filtration on the additive group underlying γ_(l+1). -/
noncomputable def tailFiltration : Filtration (Additive (gamma G l)) where
  layer t := ((gamma G (l + t)).comap (gamma G l).subtype).toAddSubgroup
  anti := by
    intro a b hab u hu
    exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G)
      (Nat.add_le_add_left hab l) hu
  first := by
    apply top_unique
    intro u _
    exact u.toMul.property
  len := Group.nilpotencyClass G
  last := by
    apply le_bot_iff.mp
    intro u hu
    have he : (u.toMul : G) ∈ gamma G (Group.nilpotencyClass G) :=
      Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_add_left _ l) hu
    rw [gamma, Subgroup.lowerCentralSeries_nilpotencyClass, Subgroup.mem_bot] at he
    exact Additive.toMul.injective (Subtype.ext he)

lemma mem_tail (t : ℕ) (u : Additive (gamma G l)) :
    u ∈ (tailFiltration G l).layer t ↔ (u.toMul : G) ∈ gamma G (l + t) := Iff.rfl

theorem difference_raises {r : ℕ} {g : G} (hg : g ∈ gamma G r) :
    (tailFiltration G l).Raises (difference (gamma G l) g) (r + 1) := by
  intro t v hv
  rw [mem_tail, difference_val, show l + (t + (r + 1)) = r + (l + t) + 1 by omega]
  exact gamma_comm G r (l + t) (Subgroup.commutator_mem_commutator hg
    ((mem_tail G l t v).mp hv))

theorem tail_generated :
    (tailFiltration G l).Generated (Set.range (difference (gamma G l))) := by
  constructor
  · rintro _ ⟨g, rfl⟩
    exact difference_raises G l (r := 0) (g := g) (Subgroup.mem_top _)
  · intro t B hb
    have he : gamma G (l + (t + 1)) ≤ B.toSubgroup'.map (gamma G l).subtype := by
      change ⁅gamma G (l + t), (⊤ : Subgroup G)⁆ ≤ _
      rw [Subgroup.commutator_comm]
      apply Subgroup.commutator_le.mpr
      intro g _ x hx
      let v : Additive (gamma G l) := Additive.ofMul ⟨x,
        Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_add_right l t) hx⟩
      have hv : v ∈ (tailFiltration G l).layer t := hx
      exact ⟨(difference (gamma G l) g v).toMul, hb _ ⟨g, rfl⟩ v hv,
        difference_val _ g v⟩
    intro u hu
    obtain ⟨w, hw, heq⟩ := he ((mem_tail G l _ u).mp hu)
    have e : w = u.toMul := Subtype.ext heq
    subst w
    exact hw

theorem tail_nonzero {i : ℕ} (hi : l + i < Group.nilpotencyClass G) :
    (tailFiltration G l).layer i ≠ ⊥ := by
  intro h
  have hb : gamma G (l + i) ≤ ⊥ := by
    intro x hx
    let v : Additive (gamma G l) := Additive.ofMul ⟨x,
      Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_add_right l i) hx⟩
    have hv : v ∈ (tailFiltration G l).layer i := hx
    rw [h, AddSubgroup.mem_bot] at hv
    exact congrArg (fun a : Additive (gamma G l) => (a.toMul : G)) hv
  exact Nat.not_le_of_lt hi
    (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (le_bot_iff.mp hb))

end LowerCentral

section Counting

variable [Finite G]

theorem subgroup_step (hp : p.Prime) (hg : IsPGroup p G) {H K : Subgroup G} (h : H < K) :
    Nat.card H * p ≤ Nat.card K := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := (hg.to_subgroup H).exists_card_eq
  obtain ⟨c, hc⟩ := (hg.to_subgroup K).exists_card_eq
  have hlt := Subgroup.card_lt_of_lt h
  rw [hb, hc, Nat.pow_lt_pow_iff_right hp.one_lt] at hlt
  rw [hb, hc, ← pow_succ, Nat.pow_le_pow_iff_right hp.one_lt]
  exact hlt

/-- Sum restricted to first coordinates in H of the commuting-pair set. -/
theorem count_in_subgroup (H : Subgroup G) :
    Nat.card (Σ x : H, Subgroup.centralizer ({(x : G)} : Set G)) ≤
      Nat.card (ConjClasses G) * Nat.card G := by
  let f : (Σ x : H, Subgroup.centralizer ({(x : G)} : Set G)) →
      {z : G × G // Commute z.1 z.2} :=
    fun u => ⟨(u.1.val, u.2.val), (Subgroup.mem_centralizer_singleton_iff.mp u.2.property).symm⟩
  rw [← card_comm_eq_card_conjClasses_mul_card]
  apply Nat.card_le_card_of_injective f
  rintro ⟨x, y⟩ ⟨z, w⟩ h
  have hx := congrArg (fun v => v.val.1) h
  have hy := congrArg (fun v => v.val.2) h
  have hxz : x = z := Subtype.ext hx
  subst z
  have hyw : y = w := Subtype.ext hy
  subst w
  rfl

/-- There is a small centralizer in any subgroup of index at most p^r. -/
theorem exists_small (hp : p.Prime) (hg : IsPGroup p G)
    (hk : Nat.card (ConjClasses G) < p ^ 4) (H : Subgroup G) (r : ℕ)
    (hr : Nat.card G ≤ Nat.card H * p ^ r) :
    ∃ x ∈ H, Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ p ^ (3 + r) := by
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite H
  by_contra! bad
  have hl (x : H) : p ^ (4 + r) ≤ Nat.card (Subgroup.centralizer ({(x : G)} : Set G)) := by
    obtain ⟨n, hn⟩ := (hg.to_subgroup (Subgroup.centralizer ({(x : G)} : Set G))).exists_card_eq
    have h := bad x.val x.property
    rw [hn, Nat.pow_lt_pow_iff_right hp.one_lt] at h
    rw [hn, Nat.pow_le_pow_iff_right hp.one_lt]
    omega
  have hs := count_in_subgroup H
  rw [Nat.card_sigma] at hs
  have hsum : Nat.card H * p ^ (4 + r) ≤ Nat.card (ConjClasses G) * Nat.card G := by
    have h := (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hl x)).trans hs
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card] using h
  exact (lt_irrefl _) (calc
    Nat.card (ConjClasses G) * Nat.card G < p ^ 4 * Nat.card G :=
      Nat.mul_lt_mul_of_pos_right hk Nat.card_pos
    _ ≤ p ^ 4 * (Nat.card H * p ^ r) := Nat.mul_le_mul_left _ hr
    _ = Nat.card H * p ^ (4 + r) := by rw [pow_add]; ac_rfl
    _ ≤ _ := hsum)

/-- If the centralizing subgroup N accounts for all but a factor p^b
of a centralizer, the p^b-th power already belongs to N. -/
theorem pow_mem_of_centralizer (hp : p.Prime) (hg : IsPGroup p G)
    (N : Subgroup G) [N.Normal] (x : G) (b : ℕ)
    (hn : N ≤ Subgroup.centralizer ({x} : Set G))
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ Nat.card N * p ^ b) :
    x ^ (p ^ b) ∈ N := by
  let : Fact p.Prime := ⟨hp⟩
  let C := Subgroup.centralizer ({x} : Set G)
  have hi : N.relIndex C ≤ p ^ b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := N))
    have he := Subgroup.relIndex_mul_card N C
    rw [inf_eq_left.mpr hn] at he
    rw [he, Nat.mul_comm (p ^ b)]
    exact hc
  obtain ⟨k, hk⟩ := (hg.to_subgroup C).exists_card_eq
  have hd := N.relIndex_dvd_card C
  rw [hk] at hd
  obtain ⟨n, _, hnr⟩ := (Nat.dvd_prime_pow hp).mp hd
  rw [hnr, Nat.pow_le_pow_iff_right hp.one_lt] at hi
  have hdv : N.relIndex C ∣ p ^ b := by rw [hnr]; exact pow_dvd_pow p hi
  obtain ⟨r, hr⟩ := hdv
  rw [hr, pow_mul]
  exact N.pow_mem (N.pow_relIndex_mem (K := C) (Subgroup.mem_centralizer_singleton_iff.mpr rfl)) _

end Counting

section Bound

variable [Finite G] [Group.IsNilpotent G]

theorem tail_commutative (G : Type*) [Group G] [Group.IsNilpotent G] {l : ℕ}
    (hl : Group.nilpotencyClass G ≤ l + l + 1) : IsMulCommutative (gamma G l) := by
  apply Subgroup.commutator_self_eq_bot_iff.mp
  exact le_bot_iff.mp ((gamma_comm G l l).trans
    (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hl).le)

omit [Finite G] in
theorem deep_centralizes {a b : ℕ} (h : Group.nilpotencyClass G ≤ a + b + 1)
    {x : G} (hx : x ∈ gamma G b) :
    gamma G a ≤ Subgroup.centralizer ({x} : Set G) := by
  have he : ⁅gamma G a, gamma G b⁆ = ⊥ :=
    le_bot_iff.mp ((gamma_comm G a b).trans
      (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h).le)
  exact (Subgroup.commutator_eq_bot_iff_le_centralizer.mp he).trans
    (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hx))

/-- The actual lower central section, given the selected elements. -/
theorem bound_of_elements (hp : p.Prime) (hp5 : 5 ≤ p) (hg : IsPGroup p G)
    {j : ℕ} (hj : Group.nilpotencyClass G = j) (hj6 : 6 < j)
    (x y : G) (hx : x ^ p ∈ gamma G (j / 2)) (hy : y ^ (p ^ 2) ∈ gamma G (j / 2))
    (hy3 : y ∈ gamma G 2)
    (hkx : Nat.card (gamma G (j / 2) ⊓ Subgroup.centralizer ({x} : Set G) : Subgroup G)
      ≤ p ^ 2)
    (hky : Nat.card (Subgroup.centralizer ({y} : Set G)) ≤ p ^ 6) :
    j ≤ 8 * p + 12 := by
  let l := j / 2
  let A := gamma G l
  let : IsMulCommutative (gamma G l) := tail_commutative G (by dsimp [l]; omega)
  have hac : A ≤ Subgroup.centralizer (A : Set G) :=
    (Subgroup.le_centralizer_iff_isMulCommutative).mpr inferInstance
  have ha : Nat.card (Additive A) = p ^ weight G p l :=
    (Nat.card_congr Additive.toMul).trans (gamma_card G hp hg l)
  have hys : (tailFiltration G l).Raises (difference A y) 3 :=
    difference_raises G l hy3
  have hxs : (tailFiltration G l).Raises (difference A x) 0 := by
    intro t v hv
    exact (tailFiltration G l).anti (Nat.le_succ t)
      (difference_raises G l (r := 0) (g := x) (Subgroup.mem_top _) t v hv)
  exact (tailFiltration G l).class_bound hp hp5 ha (tail_generated G l)
    (difference A x) (difference A y) (difference_order A x p (hac hx))
    ((card_difference_ker A x).trans hkx) hxs hys
    (difference_order A y (p ^ 2) (hac hy))
    ((card_difference_ker A y).trans ((Subgroup.card_le_of_le inf_le_right).trans hky))
    (tail_nonzero G l (by dsimp [l]; omega))

end Bound

/-- The linear class bound from the group-theoretic hypotheses. The group has
fewer than p⁴ conjugacy classes, the third lower central term has index at
most p³, and the last nontrivial lower central term has order at least p². -/
theorem class_bound_of_average [Finite G] (hp : p.Prime) (hp5 : 5 ≤ p)
    (hg : IsPGroup p G) (hk : Nat.card (ConjClasses G) < p ^ 4)
    (h3 : Nat.card G ≤ Nat.card (gamma G 2) * p ^ 3)
    (hlast : p ^ 2 ≤ Nat.card (gamma G (Group.nilpotencyClass G - 1))) :
    Group.nilpotencyClass G ≤ 8 * p + 12 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  let j := Group.nilpotencyClass G
  change j ≤ 8 * p + 12
  by_cases hj : 6 < j
  · have hstep₁ := subgroup_step hp hg (gamma_lt G (i := j - 2) (by change _ < j; omega))
    have hstep₂ := subgroup_step hp hg (gamma_lt G (i := j - 3) (by change _ < j; omega))
    rw [show j - 2 + 1 = j - 1 by omega] at hstep₁
    rw [show j - 3 + 1 = j - 2 by omega] at hstep₂
    have h4 : p ^ 4 ≤ Nat.card (gamma G (j - 3)) := by
      calc
        _ = p ^ 2 * p * p := by ring
        _ ≤ Nat.card (gamma G (j - 1)) * p * p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlast)
        _ ≤ Nat.card (gamma G (j - 2)) * p := Nat.mul_le_mul_right _ hstep₁
        _ ≤ _ := hstep₂
    obtain ⟨x, _, hcx⟩ := exists_small hp hg hk ⊤ 0 (by rw [Subgroup.card_top, pow_zero, mul_one])
    obtain ⟨y, hy, hcy⟩ := exists_small hp hg hk (gamma G 2) 3 h3
    change Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ p ^ 3 at hcx
    change Nat.card (Subgroup.centralizer ({y} : Set G)) ≤ p ^ 6 at hcy
    have hz : gamma G (j - 1) ≤ Subgroup.centralizer ({x} : Set G) :=
      deep_centralizes (b := 0) (by change j ≤ _; omega) (Subgroup.mem_top _)
    have hn : gamma G (j - 3) ≤ Subgroup.centralizer ({y} : Set G) :=
      deep_centralizes (by change j ≤ _; omega) hy
    have hxZ : x ^ (p ^ 1) ∈ gamma G (j - 1) :=
      pow_mem_of_centralizer hp hg _ x 1 hz (hcx.trans (by
        rw [show p ^ 3 = p ^ 2 * p ^ 1 by ring]
        exact Nat.mul_le_mul_right _ hlast))
    rw [pow_one] at hxZ
    have hyN : y ^ (p ^ 2) ∈ gamma G (j - 3) :=
      pow_mem_of_centralizer hp hg _ y 2 hn (hcy.trans (by
        rw [show p ^ 6 = p ^ 4 * p ^ 2 by ring]
        exact Nat.mul_le_mul_right _ h4))
    have hxa : x ∉ gamma G (j / 2) := by
      intro hm
      have hs : gamma G (j - 3) ≤ Subgroup.centralizer ({x} : Set G) :=
        deep_centralizes (by change j ≤ _; omega) hm
      have hbad := h4.trans ((Subgroup.card_le_of_le hs).trans hcx)
      rw [Nat.pow_le_pow_iff_right hp.one_lt] at hbad
      omega
    have hlt : gamma G (j / 2) ⊓ Subgroup.centralizer ({x} : Set G) <
        Subgroup.centralizer ({x} : Set G) := by
      apply lt_of_le_not_ge inf_le_right
      intro h
      exact hxa (h (Subgroup.mem_centralizer_singleton_iff.mpr rfl)).1
    have hfx : Nat.card (gamma G (j / 2) ⊓ Subgroup.centralizer ({x} : Set G) : Subgroup G)
        ≤ p ^ 2 := by
      apply Nat.le_of_mul_le_mul_right _ hp.pos
      rw [← pow_succ]
      exact (subgroup_step hp hg hlt).trans hcx
    exact bound_of_elements hp hp5 hg rfl hj x y
      (Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G)
        (show j / 2 ≤ j - 1 by omega) hxZ)
      (Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G)
        (show j / 2 ≤ j - 3 by omega) hyN)
      hy hfx hcy
  · omega

end Kourovka1489.Power
