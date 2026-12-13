import K228.AlignArch

namespace K228.Alignment

universe u
variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- The subgroup of elements bounded in both directions by powers of a. -/
def upper (a : G) : Subgroup G where
  carrier := { x | ∃ m : ℕ, x ≤ a ^ m ∧ x⁻¹ ≤ a ^ m }
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hm, hm'⟩ ⟨n, hn, hn'⟩
    refine ⟨m+n, ?_, ?_⟩
    · rw [pow_add]
      exact mul_le_mul' hm hn
    · rw [mul_inv_rev, Nat.add_comm, pow_add]
      exact mul_le_mul' hn' hm'
  inv_mem' := by
    rintro x ⟨m, hm, hm'⟩
    exact ⟨m, hm', by simpa using hm⟩

private lemma small_mul {a x y : G} (hx : ∀ n : ℕ, x ^ n < a)
    (hy : ∀ n : ℕ, y ^ n < a) (n : ℕ) : (x*y) ^ n < a := by
  have hm : x * y ≤ max x y ^ 2 := by
    rw [pow_two]
    exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)
  apply lt_of_le_of_lt (pow_le_pow_left' hm n)
  rw [← pow_mul]
  rcases max_choice x y with h|h
  · rw [h]; apply hx
  · rw [h]; apply hy

/-- The infinitesimals relative to a. -/
def lower {a : G} (ha : 1 < a) : Subgroup G where
  carrier := { x | ∀ n : ℕ, x ^ n < a ∧ (x⁻¹) ^ n < a }
  one_mem' := by intro n; simpa using ha
  mul_mem' := by
    intro x y hx hy n
    rw [mul_inv_rev]
    exact ⟨small_mul (fun i => (hx i).1) (fun i => (hy i).1) _,
           small_mul (fun i => (hy i).2) (fun i => (hx i).2) _⟩
  inv_mem' := by
    intro x hx n
    exact ⟨(hx n).2, by simpa using (hx n).1⟩

variable {a : G} (ha : 1 < a)

lemma lower_conv : Conv (lower ha) := by
  constructor
  intro x hx y hy z hz n
  exact ⟨(pow_le_pow_left' hz.2 n).trans_lt (hy n).1,
         (pow_le_pow_left' (inv_le_inv_iff.mpr hz.1) n).trans_lt (hx n).2⟩

lemma lower_le_upper : lower ha ≤ upper a := by
  intro x hx
  exact ⟨1, by simpa using (hx 1).1.le, by simpa using (hx 1).2.le⟩

include ha in
lemma self_mem_upper : a ∈ upper a :=
  ⟨1, by simp, by simpa using (inv_le_one'.mpr ha.le).trans ha.le⟩

lemma self_notMem_lower : a ∉ lower ha := by
  intro h
  simpa using (h 1).1

private lemma small_conj {g x : G} (hg : g ∈ upper a) (hx : ∀ n : ℕ, x ^ n < a)
    (n : ℕ) : (MulAut.conj g x) ^ n < a := by
  obtain ⟨m, hm, hm'⟩ := hg
  by_contra! h
  have hbig := pow_le_pow_left' h (m+1+m)
  rw [← pow_mul, ← map_pow, MulAut.conj_apply] at hbig
  have hsmall := mul_lt_mul_of_lt_of_le (mul_lt_mul_of_le_of_lt hm (hx (n*(m+1+m)))) hm'
  rw [← pow_succ, ← pow_add] at hsmall
  exact (not_lt_of_ge hbig) hsmall

lemma lower_conj {g x : G} (hg : g ∈ upper a) (hx : x ∈ lower ha) :
    g * x * g⁻¹ ∈ lower ha := by
  intro n
  change (MulAut.conj g x) ^ n < a ∧ (MulAut.conj g x)⁻¹ ^ n < a
  rw [← map_inv]
  exact ⟨small_conj hg (fun i => (hx i).1) _, small_conj hg (fun i => (hx i).2) _⟩

lemma upper_normalizes : upper a ≤ Subgroup.normalizer (lower ha : Set G) := by
  intro g hg
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨lower_conj ha hg, fun h => ?_⟩
  have ht := lower_conj ha ((upper a).inv_mem hg) h
  simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using ht

/-- The subgroup order instances are kept local to this construction. -/
lemma upperLeft (a : G) : MulLeftMono (upper a) :=
  ⟨fun g x y h => mul_le_mul_right (show (x:G) ≤ (y:G) from h) g.val⟩

lemma upperRight (a : G) : MulRightMono (upper a) :=
  ⟨fun g x y h => mul_le_mul_left (show (x:G) ≤ (y:G) from h) g.val⟩

attribute [local instance] upperLeft upperRight

def base (ha : 1 < a) : upper a := ⟨a, self_mem_upper ha⟩

lemma jump :
    ∃ (Q : Type u) (_ : Group Q) (_ : LinearOrder Q) (_ : MulLeftMono Q) (_ : MulRightMono Q)
      (π : upper a →* Q), Monotone π ∧ (∀ x, π x = 1 ↔ x.val ∈ lower ha) ∧
        1 < π (base ha) ∧ Arch Q := by
  let D := (lower ha).subgroupOf (upper a)
  have hn : D.Normal := (Subgroup.normal_subgroupOf_iff (lower_le_upper ha)).mpr
    (fun _ _ hx hg => lower_conj ha hg hx)
  have hc : Conv D := by
    constructor
    intro x hx y hy z hz
    exact (lower_conv ha).out hx hy (show z.val ∈ Set.Icc x.val y.val from hz)
  obtain ⟨Q, iq, io, il, ir, π, sur, mono, ker⟩ := convQuotient D hc
  have ker' (x : upper a) : π x = 1 ↔ x.val ∈ lower ha := ker x
  refine ⟨Q, iq, io, il, ir, π, mono, ker', ?_, ?_⟩
  · have h₁ := mono (show (1 : upper a) ≤ base ha from ha.le)
    rw [map_one] at h₁
    exact lt_of_le_of_ne h₁ (fun h => self_notMem_lower ha ((ker' _).mp h.symm))
  intro p hp q
  obtain ⟨x, rfl⟩ := sur p
  obtain ⟨y, rfl⟩ := sur q
  have hx : 1 < x := by
    by_contra! h
    exact hp.not_ge (by simpa using mono h)
  have hm : ∃ n : ℕ, a ≤ x.val ^ n := by
    by_contra! h
    apply hp.ne'
    apply (ker' x).mpr
    intro n
    have hk := pow_le_pow_left' (inv_le_one'.mpr (show (1:G) ≤ x.val from hx.le)) n
    exact ⟨h n, lt_of_le_of_lt (by simpa using hk) ha⟩
  obtain ⟨n, hn⟩ := hm
  obtain ⟨m, hm, _⟩ := y.property
  refine ⟨n * m + 1, lt_of_le_of_lt ?_ (pow_lt_pow_right' hp (Nat.lt_succ_self _))⟩
  rw [← map_pow]
  apply mono
  change y.val ≤ (x ^ (n * m)).val
  rw [Subgroup.coe_pow, pow_mul]
  exact hm.trans (pow_le_pow_left' hn m)

end K228.Alignment
