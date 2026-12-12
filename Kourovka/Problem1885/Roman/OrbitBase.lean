import Roman.Basic
import Roman.Rec

/-! Exponent separation in an abelian-by-cyclic subgroup. -/

open scoped Pointwise

namespace Roman.Orbit

variable {G : Type*} [Group G] {a t : G}

def sh (a t : G) (i : ℤ) := t^i * a * (t^i)⁻¹

@[simp] theorem sh_zero (a t : G) : sh a t 0 = a := by simp [sh]

theorem sh_add (a t : G) (j i : ℤ) :
    MulAut.conj (t^j) (sh a t i) = sh a t (j+i) := by
  simp only [sh, MulAut.conj_apply, zpow_add, mul_inv_rev, mul_assoc]

def A (a t : G) := Subgroup.closure (Set.range (sh a t))

theorem sh_mem (a t : G) (i : ℤ) : sh a t i ∈ A a t :=
  Subgroup.subset_closure ⟨i, rfl⟩

theorem a_mem (a t : G) : a ∈ A a t := by simpa using sh_mem a t 0

theorem conj_mem {x : G} (hx : x ∈ A a t) (i : ℤ) :
    MulAut.conj (t^i) x ∈ A a t := by
  have hs : A a t ≤ (A a t).comap (MulAut.conj (t^i)).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    change MulAut.conj (t^i) (sh a t j) ∈ A a t
    rw [sh_add]
    exact sh_mem _ _ _
  exact hs hx

structure Free (a t : G) : Prop where
  comm : ∀ i j : ℤ, Commute (sh a t i) (sh a t j)
  aper : ∀ n : ℕ, 0 < n → ¬ Commute (t^n) a

theorem Free.rev (h : Free a t) : Free a t⁻¹ := by
  constructor
  · intro i j
    simpa only [sh, inv_zpow, zpow_neg] using h.comm (-i) (-j)
  · intro n hn hc
    apply h.aper n hn
    simpa only [inv_pow, inv_inv] using hc.inv_left

theorem Free.ab (h : Free a t) : IsMulCommutative (A a t) := by
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact h.comm i j

theorem Free.cmt (h : Free a t) {x y : G} (hx : x ∈ A a t) (hy : y ∈ A a t) :
    Commute x y := by
  have := h.ab
  exact setLike_mul_comm hx hy

theorem Free.separate (h : Free a t) {i : ℤ} (hi : t^i ∈ A a t) : i = 0 := by
  have hc := h.cmt hi (a_mem a t)
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · by_contra hh
    exact h.aper n (by omega) (by simpa only [zpow_natCast] using hc)
  · by_contra hh
    exact h.aper n (by omega) (by simpa only [zpow_neg, zpow_natCast, inv_inv] using hc.inv_left)

theorem Free.compare (h : Free a t) {x y : G} {i j : ℤ}
    (hx : x ∈ A a t) (hy : y ∈ A a t) (he : x * t^i = y * t^j) :
    i = j ∧ x = y := by
  have hmem : t^(i-j) ∈ A a t := by
    rw [zpow_sub, show t^i * (t^j)⁻¹ = x⁻¹ * (x * t^i) * (t^j)⁻¹ by group, he]
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using
      (show x⁻¹ * (y * t^j) * (t^j)⁻¹ ∈ A a t by
        simpa only [mul_assoc, mul_inv_cancel, mul_one] using
          (A a t).mul_mem ((A a t).inv_mem hx) hy)
  have hidx : i = j := sub_eq_zero.mp (h.separate hmem)
  subst j
  exact ⟨rfl, mul_right_cancel he⟩

theorem Free.inj (h : Free a t) : Function.Injective (sh a t) := by
  intro i j he
  have hz : sh a t (i-j) = a := by
    have hh := congrArg (MulAut.conj (t^(-j))) he
    rw [sh_add, sh_add, neg_add_cancel, sh_zero, show -j+i = i-j by omega] at hh
    exact hh
  have hc : Commute (t^(i-j)) a := mul_inv_eq_iff_eq_mul.mp hz
  rcases Int.eq_nat_or_neg (i-j) with ⟨n, hn | hn⟩
  · by_contra hne
    rw [hn, zpow_natCast] at hc
    exact h.aper n (by omega) hc
  · by_contra hne
    rw [hn, zpow_neg, zpow_natCast] at hc
    exact h.aper n (by omega) (by simpa only [inv_inv] using hc.inv_left)

def orbit (a t : G) : Set G := Set.range fun n : ℕ => sh a t n

theorem Free.infinite (h : Free a t) : (orbit a t).Infinite :=
  Set.infinite_range_of_injective (fun _ _ he => Int.ofNat_inj.mp (h.inj he))

theorem orbit_le (a t : G) : orbit a t ⊆ A a t := by
  rintro _ ⟨n, rfl⟩
  exact sh_mem _ _ _

def S (a t : G) : Set G :=
  (Set.range fun n : ℕ => t ^ n) * {a} * (Set.range fun n : ℕ => (t⁻¹) ^ n)

theorem rat_S (a t : G) : RatSet (S a t) :=
  ((RatSet.powers t).mul (RatSet.singleton a)).mul (RatSet.powers t⁻¹)

theorem orbit_S (a t : G) : orbit a t ⊆ S a t := by
  rintro _ ⟨n, rfl⟩
  simp only [sh, zpow_natCast]
  exact ⟨_, ⟨_, ⟨n, rfl⟩, a, rfl, rfl⟩, _, ⟨n, inv_pow t n⟩, rfl⟩

theorem S_shape {x : G} (hx : x ∈ S a t) :
    ∃ (n : ℕ) (k : ℤ), k ≤ n ∧ sh a t n * t^k = x := by
  rcases hx with ⟨_, ⟨_, ⟨n, rfl⟩, _, rfl, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
  refine ⟨n, (n : ℤ)-m, by omega, ?_⟩
  simp only [sh, zpow_sub, zpow_natCast, inv_pow]
  group

theorem Free.rat_orbit (h : Free a t) (ic : IC G) (fg : (A a t).FG) :
    RatSet (orbit a t) := by
  have he : orbit a t = S a t ∩ (A a t : Set G) := by
    refine Set.Subset.antisymm (fun _ hx => ⟨orbit_S a t hx, orbit_le a t hx⟩) ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨n, k, -, rfl⟩ := S_shape hx
    have hk : k = 0 := h.separate (by
      simpa only [inv_mul_cancel_left] using
        (A a t).mul_mem ((A a t).inv_mem (sh_mem a t n)) hx')
    exact ⟨n, by simp [hk]⟩
  rw [he]
  exact ic (rat_S _ _) (RatSet.subgroup fg)

end Roman.Orbit
