import Basic

set_option autoImplicit false
noncomputable section

namespace Conrad
namespace PrimeMarkers

variable {I : Type}

/-- Each label has its own prime. All coordinates and all summands
tested with that label share the same bound at that prime. -/
abbrev Label := Unit ⊕ ((ℕ × Bool) ⊕ (ℤ × ℤ))

def root : Label := Sum.inl ()
def bit (n : ℕ) (d : Bool) : Label := Sum.inr (Sum.inl (n, d))
def graph (s t : ℤ) : Label := Sum.inr (Sum.inr (s, t))

def primes : Label ↪ Nat.Primes := by
  let h := Countable.exists_injective_nat Label
  exact (Function.Embedding.mk h.choose h.choose_spec).trans (Infinite.natEmbedding Nat.Primes)

def p (a : Label) : ℕ := (primes a).val

instance (a : Label) : Fact (p a).Prime := ⟨(primes a).property⟩

theorem p_injective : Function.Injective p := by
  intro a b h
  exact primes.injective (Subtype.ext h)

section Bounds

variable (L : Label → J → E I →ₗ[ℚ] V I)

/-- This is the intersection of inverse images of the local integer lattices. -/
def group : AddSubgroup (E I) where
  carrier := {x | ∀ a k i, padicNorm (p a) (L a k x i) ≤ 1}
  zero_mem' := by
    intro a k i
    rw [map_zero, Finsupp.zero_apply, padicNorm.zero]
    exact zero_le_one
  add_mem' := by
    intro x y hx hy a k i
    rw [map_add, Finsupp.add_apply]
    exact padicNorm.nonarchimedean.trans (max_le (hx a k i) (hy a k i))
  neg_mem' := by
    intro x hx a k i
    rw [map_neg, Finsupp.neg_apply, padicNorm.neg]
    exact hx a k i

theorem mem_of_integral (x : E I) (h : ∀ a k, Integral (L a k x)) : x ∈ group L := by
  intro a k i
  obtain ⟨z, hz⟩ := h a k i
  rw [hz]
  exact padicNorm.of_int z

/-- A vector killed by all tests for a label can be divided by
any power of that label's prime without leaving the subgroup. -/
theorem lift_power (x : group L) (a : Label) (hx : ∀ k, L a k x.val = 0) (n : ℕ) :
    ∃ y : group L, (p a ^ n) • y = x := by
  let m := p a ^ n
  have hm : (m : ℚ) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (primes a).property.ne_zero
  have hy : (m : ℚ)⁻¹ • x.val ∈ group L := by
    intro b k i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hb : b = a
    · subst b
      rw [hx k, Finsupp.zero_apply, mul_zero, padicNorm.zero]
      exact zero_le_one
    · have hu : padicNorm (p b) (m : ℚ) = 1 := by
        dsimp [m]
        rw [Nat.cast_pow, IsAbsoluteValue.abv_pow (padicNorm (p b)),
          padicNorm.padicNorm_of_prime_of_ne (p_injective.ne hb), one_pow]
      rw [inv_mul_eq_div, padicNorm.div, hu, div_one]
      exact x.property b k i
  refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
  change m • ((m : ℚ)⁻¹ • x.val) = x.val
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hm]

/-- Every map commuting with multiplication by naturals respects the
simultaneous kernel at a fixed label. -/
theorem preserves (f : group L → group L)
    (hf : ∀ (n : ℕ) x, f (n • x) = n • f x)
    (x : group L) (a : Label) (hx : ∀ k, L a k x.val = 0) :
    ∀ k, L a k (f x).val = 0 := by
  intro k
  ext i
  rw [Finsupp.zero_apply]
  by_contra h
  have hpos : 0 < padicNorm (p a) (L a k (f x).val i) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero h))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos
    (padicNorm.padicNorm_p_lt_one_of_prime (p := p a))
  obtain ⟨y, hy⟩ := lift_power L x a hx n
  have heq : (f x).val = (p a ^ n) • (f y).val := by
    rw [← hy, hf]
    rfl
  apply hn.not_ge
  rw [heq, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_pow,
    padicNorm.mul, IsAbsoluteValue.abv_pow (padicNorm (p a))]
  exact mul_le_of_le_one_right (pow_nonneg (padicNorm.nonneg _) _) ((f y).property a k i)

end Bounds

section Tests

variable (T : J → V I →ₗ[ℚ] V I)

/-- Collapse the auxiliary summands by applying the indicated maps, then summing. -/
def total (S : J → V I →ₗ[ℚ] V I) : W I →ₗ[ℚ] V I :=
  Finsupp.lsum ℚ S

theorem total_single (S : J → V I →ₗ[ℚ] V I) (j : J) (v : V I) :
    total S (Finsupp.single j v) = S j v :=
  Finsupp.lsum_single ℚ S j v

def component (k : J) : E I →ₗ[ℚ] V I :=
  (Finsupp.lapply k).comp (LinearMap.snd ℚ (V I) (W I))

def relation (s t : ℤ) : E I →ₗ[ℚ] V I :=
  LinearMap.fst ℚ (V I) (W I) -
    ((s • total T + t • total (fun _ : J => (LinearMap.id : V I →ₗ[ℚ] V I))).comp
      (LinearMap.snd ℚ (V I) (W I)))

theorem relation_apply (s t : ℤ) (x : E I) :
    relation T s t x =
      x.1 - (s • total T x.2 + t • total (fun _ => LinearMap.id) x.2) := rfl

def test : Label → J → E I →ₗ[ℚ] V I
  | Sum.inl _, k => component k
  | Sum.inr (Sum.inl (n, d)), k => if k n = d then 0 else component k
  | Sum.inr (Sum.inr (s, t)), _ => relation T s t

theorem test_root (k : J) (x : E I) : test T root k x = x.2 k := rfl

theorem test_bit (n : ℕ) (d : Bool) (k : J) (x : E I) :
    test T (bit n d) k x = if k n = d then 0 else x.2 k := by
  change (if k n = d then (0 : E I →ₗ[ℚ] V I) else component k) x = _
  split <;> rfl

theorem test_graph (j k : J) (s t : ℤ) (x : E I) (v : V I)
    (hx : x.2 = Finsupp.single j v) :
    test T (graph s t) k x = x.1 - (s • T j v + t • v) := by
  change relation T s t x = _
  rw [relation_apply, hx, total_single, total_single, LinearMap.id_apply]

theorem graph_iff (j : J) (s t : ℤ) (x : E I) :
    OnGraph T j s t x ↔
      (∀ n k, test T (bit n (j n)) k x = 0) ∧ (∀ k, test T (graph s t) k x = 0) := by
  classical
  constructor
  · rintro ⟨v, hw, hv⟩
    constructor
    · intro n k
      rw [test_bit, hw]
      split_ifs with h
      · rfl
      · have hne : j ≠ k := by
          intro he
          exact h (congrFun he.symm n)
        exact Finsupp.single_eq_of_ne' hne
    · intro k
      rw [test_graph T j k s t x v hw, hv, sub_self]
  · rintro ⟨hb, hg⟩
    have hw : x.2 = Finsupp.single j (x.2 j) := by
      apply Finsupp.ext
      intro k
      by_cases h : j = k
      · subst k
        rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' h]
        have hn : ∃ n, k n ≠ j n := by
          by_contra! he
          exact h (funext he).symm
        obtain ⟨n, hn⟩ := hn
        simpa only [test_bit, ite_eq_right hn] using hb n k
    refine ⟨x.2 j, hw, ?_⟩
    have h := hg j
    rw [test_graph T j j s t x _ hw] at h
    exact sub_eq_zero.mp h

end Tests

theorem integral_zero : Integral (0 : V I) := by
  intro i
  exact ⟨0, by simp⟩

theorem integral_single (i : I) : Integral (Finsupp.single i (1 : ℚ)) := by
  classical
  intro k
  by_cases h : i = k
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by rw [Finsupp.single_eq_of_ne' h, Int.cast_zero]⟩

theorem clear (v : V I) : ∃ m : ℕ, 0 < m ∧ Integral (m • v) := by
  classical
  let m : ℕ := ∏ i ∈ v.support, (v i).den
  refine ⟨m, Finset.prod_pos (fun i _ => (v i).pos), ?_⟩
  intro i
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  by_cases hi : i ∈ v.support
  · have hd : (v i).den ∣ m := Finset.dvd_prod_of_mem (fun k => (v k).den) hi
    obtain ⟨d, hd⟩ := hd
    refine ⟨(v i).num * (d : ℤ), ?_⟩
    rw [mul_comm, hd, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num,
      Int.cast_mul, Int.cast_natCast]
  · have h : v i = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hi)
    exact ⟨0, by rw [h, mul_zero, Int.cast_zero]⟩

theorem mem_pair (T : J → V I →ₗ[ℚ] V I) (hT : ∀ j x, Integral x → Integral (T j x))
    (j : J) (u v : V I) (hu : Integral u) (hv : Integral v) :
    (u, Finsupp.single j v) ∈ group (test T) := by
  classical
  have hw (k : J) : Integral (Finsupp.single j v k) := by
    by_cases h : j = k
    · subst k
      rw [Finsupp.single_eq_same]
      exact hv
    · rw [Finsupp.single_eq_of_ne' h]
      exact integral_zero
  apply mem_of_integral
  rintro (⟨⟩ | (⟨n, d⟩ | ⟨s, t⟩)) k
  · exact hw k
  · change Integral (test T (bit n d) k _)
    rw [test_bit]
    split
    · exact integral_zero
    · exact hw k
  · change Integral (test T (graph s t) k (u, Finsupp.single j v))
    rw [test_graph T j k s t _ v rfl]
    intro i
    obtain ⟨a, ha⟩ := hu i
    obtain ⟨b, hb⟩ := hT j v hv i
    obtain ⟨c, hc⟩ := hv i
    refine ⟨a - (s * b + t * c), ?_⟩
    change (u - (s • T j v + t • v)) i = _
    rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      zsmul_eq_mul, zsmul_eq_mul, ha, hb, hc, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_mul]

end PrimeMarkers

open PrimeMarkers

theorem markers {I : Type} (T : J → V I →ₗ[ℚ] V I)
    (hT : ∀ j x, Integral x → Integral (T j x)) :
    ∃ G : AddSubgroup (E I), Stable T G := by
  refine ⟨group (test T), ?_, ?_, ?_⟩
  · intro i
    simpa only [Finsupp.single_zero] using
      mem_pair T hT (fun _ => false) _ 0 (integral_single i) integral_zero
  · intro j v
    obtain ⟨m, hm, hmv⟩ := clear v
    exact ⟨m, hm, mem_pair T hT j 0 _ integral_zero hmv⟩
  · intro f hf
    constructor
    · intro x hx
      apply Finsupp.ext
      intro k
      rw [Finsupp.zero_apply]
      exact preserves (test T) f hf x root (fun j => by rw [test_root, hx, Finsupp.zero_apply]) k
    · intro j s t x hx
      rw [graph_iff] at hx ⊢
      exact ⟨fun n => preserves (test T) f hf x _ (hx.1 n),
        preserves (test T) f hf x _ hx.2⟩

end Conrad
