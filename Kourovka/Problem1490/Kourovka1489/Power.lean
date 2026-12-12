import Mathlib

/-!
The endomorphism argument for the absolute linear bound. Endomorphisms act on
the left. Multiplication is composition, so the ring need not be commutative.
-/

namespace Kourovka1489.Power

open Finset

variable {A : Type*} [AddCommGroup A] {p : ℕ}

/-- The underlying homomorphism of an endomorphism. -/
abbrev asHom (X : AddMonoid.End A) : A →+ A := X

/-- Kernel of the endomorphism acting on A. -/
abbrev ker (X : AddMonoid.End A) := (asHom X).ker

/-- Image of the endomorphism acting on A. -/
abbrev image (X : AddMonoid.End A) := (asHom X).range

private lemma mul_apply (X Y : AddMonoid.End A) (v : A) :
    (X * Y) v = X (Y v) := rfl

private lemma add_apply (X Y : AddMonoid.End A) (v : A) :
    (X + Y) v = X v + Y v := rfl

private lemma sub_apply (X Y : AddMonoid.End A) (v : A) :
    (X - Y) v = X v - Y v := rfl

private lemma sum_drop_two {R : Type*} [AddCommMonoid R] (f : ℕ → R)
    (m : ℕ) (h : m + 2 = p) :
    ∑ i ∈ range p, f i = (∑ k ∈ range m, f (k + 2)) + f 1 + f 0 := by
  rw [← h, sum_range_succ', sum_range_succ']

private lemma powers_stable (X : AddMonoid.End A) (B : AddSubgroup A)
    (hs : ∀ u ∈ B, X u ∈ B) (v : A) (hv : X v ∈ B) (n : ℕ) :
    (X ^ (n + 1)) v ∈ B := by
  induction n with
  | zero => simpa only [zero_add, pow_one] using hv
  | succ n ih =>
    rw [pow_succ', mul_apply]
    exact hs _ ih

/-- The binomial terms of degrees 2 through p−1 are in X(pB). -/
private lemma middle_terms (hp : p.Prime) (X : AddMonoid.End A) (B : AddSubgroup A)
    (hs : ∀ u ∈ B, X u ∈ B) (v : A) (hv : X v ∈ B) (m : ℕ) (hm : m + 2 ≤ p) :
    ∃ w ∈ B, (∑ k ∈ range m, X ^ (k + 2) * (p.choose (k + 2) : AddMonoid.End A)) v =
      X (p • w) := by
  induction m with
  | zero =>
    refine ⟨0, B.zero_mem, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨w, hw, he⟩ := ih (by omega)
    obtain ⟨r, hr⟩ := hp.dvd_choose_self (k := m + 2) (by omega) (by omega)
    have hx := powers_stable X B hs v hv m
    refine ⟨w + r • (X ^ (m + 1)) v, B.add_mem hw (nsmul_mem hx _), ?_⟩
    rw [sum_range_succ, add_apply, he, mul_apply, AddMonoid.End.natCast_apply, hr,
      pow_succ' X (m + 1), mul_apply, smul_add, map_add, mul_smul]
    simp only [map_nsmul]

/-- Binomial expansion, keeping track of the subgroup containing the error. -/
theorem binomial_action (hp : p.Prime) (X : AddMonoid.End A) (B : AddSubgroup A)
    (hs : ∀ u ∈ B, X u ∈ B) (v : A) (hv : X v ∈ B) :
    ∃ w ∈ B, ((1 + X) ^ p - 1) v = X (p • v) + X (p • w) + (X ^ p) v := by
  have h2 := hp.two_le
  obtain ⟨w, hw, he⟩ := middle_terms hp X B hs v hv (p - 2) (by omega)
  refine ⟨w, hw, ?_⟩
  have hsum : (1 + X) ^ p =
      (∑ k ∈ range (p - 2), X ^ (k + 2) * (p.choose (k + 2) : AddMonoid.End A)) +
      X * (p : AddMonoid.End A) + 1 + X ^ p := by
    rw [add_comm (1 : AddMonoid.End A), (Commute.one_right X).add_pow, sum_range_succ,
      sum_drop_two _ (p - 2) (by omega)]
    simp only [one_pow, mul_one, pow_zero, pow_one, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.cast_one]
  rw [hsum, sub_apply, add_apply, add_apply, add_apply, he, mul_apply,
    AddMonoid.End.natCast_apply, AddMonoid.End.one_apply]
  abel

/-- Multiplying by an endomorphism identifies its image index with its
kernel cardinality on a finite abelian group. -/
theorem index_range_eq_card_ker [Finite A] (X : AddMonoid.End A) :
    (image X).index = Nat.card (ker X) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := image X))
  rw [AddSubgroup.index_mul_card]
  exact (AddSubgroup.card_ker_mul_card_range (asHom X)).symm

/-- The kernel of the n-th power grows at most geometrically. -/
theorem card_ker_pow_le [Finite A] (X : AddMonoid.End A) (n : ℕ) :
    Nat.card (ker (X ^ n)) ≤ Nat.card (ker X) ^ n := by
  induction n with
  | zero =>
    have h : ker (X ^ 0) = ⊥ := by
      ext v
      change (X ^ 0) v = 0 ↔ v = 0
      rw [pow_zero, AddMonoid.End.one_apply]
    rw [h, AddSubgroup.card_bot, pow_zero]
  | succ n ih =>
    let K := ker (X ^ (n + 1))
    have h : K.map (asHom X) ≤ ker (X ^ n) := by
      rintro _ ⟨v, hv, rfl⟩
      change (X ^ n) (X v) = 0
      change (X ^ (n + 1)) v = 0 at hv
      rwa [pow_succ, mul_apply] at hv
    have he := AddSubgroup.relIndex_mul_card (ker X) K
    rw [AddSubgroup.relIndex_ker K (asHom X)] at he
    calc
      Nat.card K = Nat.card (K.map (asHom X)) * Nat.card (ker X ⊓ K :) := he.symm
      _ ≤ Nat.card (ker X) ^ n * Nat.card (ker X) :=
        Nat.mul_le_mul ((AddSubgroup.card_le_of_le h).trans ih)
          (AddSubgroup.card_le_of_le inf_le_left)
      _ = _ := (pow_succ _ _).symm

/-- If 1 + X has order dividing p, its difference operator satisfies X^p A ⊆ pA. -/
theorem range_pow_le (hp : p.Prime) (X : AddMonoid.End A) (hx : (1 + X) ^ p = 1) :
    image (X ^ p) ≤ image (p : AddMonoid.End A) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, _, he⟩ := binomial_action hp X ⊤ (by simp) v (by simp)
  rw [hx, sub_self, AddMonoid.End.zero_apply] at he
  refine ⟨-(X v + X w), ?_⟩
  change p • (-(X v + X w)) = (X ^ p) v
  rw [smul_neg, smul_add, ← map_nsmul, ← map_nsmul]
  exact neg_eq_of_add_eq_zero_right he.symm

/-- The first small-centralizer estimate on the actual additive group. -/
theorem index_p_le [Finite A] (hp : p.Prime) (X : AddMonoid.End A)
    (hx : (1 + X) ^ p = 1) (hk : Nat.card (ker X) ≤ p ^ 2) :
    (image (p : AddMonoid.End A)).index ≤ p ^ (2 * p) := by
  calc
    _ ≤ (image (X ^ p)).index :=
      AddSubgroup.index_antitone (range_pow_le hp X hx)
    _ = Nat.card (ker (X ^ p)) := index_range_eq_card_ker _
    _ ≤ Nat.card (ker X) ^ p := card_ker_pow_le _ _
    _ ≤ (p ^ 2) ^ p := Nat.pow_le_pow_left hk _
    _ = _ := (pow_mul _ _ _).symm

/-- The subgroup pB, as a subgroup of the ambient additive group. -/
def multiples (p : ℕ) (B : AddSubgroup A) : AddSubgroup A :=
  B.map (asHom (p : AddMonoid.End A))

theorem mem_multiples {B : AddSubgroup A} {v : A} :
    v ∈ multiples p B ↔ ∃ u ∈ B, p • u = v := Iff.rfl

/-- The same estimate applies to every stable subgroup without requiring that
the kernel of X be contained in that subgroup. -/
theorem card_stable_le [Finite A] (hp : p.Prime) (X : AddMonoid.End A)
    (hx : (1 + X) ^ p = 1) (hk : Nat.card (ker X) ≤ p ^ 2)
    (B : AddSubgroup A) (hs : ∀ u ∈ B, X u ∈ B) :
    Nat.card B ≤ Nat.card (multiples p B) * p ^ (2 * p) := by
  have hmap : B.map (asHom (X ^ p)) ≤ multiples p B := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, he⟩ := binomial_action hp X B hs v (hs v hv)
    rw [hx, sub_self, AddMonoid.End.zero_apply] at he
    refine mem_multiples.mpr ⟨-(X v + X w), B.neg_mem (B.add_mem (hs _ hv) (hs _ hw)), ?_⟩
    change p • (-(X v + X w)) = (X ^ p) v
    rw [smul_neg, smul_add, ← map_nsmul, ← map_nsmul]
    exact neg_eq_of_add_eq_zero_right he.symm
  have he := AddSubgroup.relIndex_mul_card (ker (X ^ p)) B
  rw [AddSubgroup.relIndex_ker B (asHom (X ^ p))] at he
  rw [← he]
  apply Nat.mul_le_mul (AddSubgroup.card_le_of_le hmap)
  calc
    _ ≤ Nat.card (ker (X ^ p)) := AddSubgroup.card_le_of_le inf_le_left
    _ ≤ Nat.card (ker X) ^ p := card_ker_pow_le _ _
    _ ≤ (p ^ 2) ^ p := Nat.pow_le_pow_left hk _
    _ = _ := (pow_mul _ _ _).symm

/-- In a finite abelian p-group every strict inclusion costs a factor of p. -/
theorem card_step [Finite A] (hp : p.Prime) {m : ℕ} (ha : Nat.card A = p ^ m)
    {B C : AddSubgroup A} (h : B < C) : Nat.card B * p ≤ Nat.card C := by
  have hh (D : AddSubgroup A) : Nat.card D ∣ p ^ m := by
    rw [← ha]
    exact AddSubgroup.card_addSubgroup_dvd_card D
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp (hh B)
  obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hp).mp (hh C)
  have hlt := AddSubgroup.card_lt_of_lt h
  rw [hb, hc, Nat.pow_lt_pow_iff_right hp.one_lt] at hlt
  rw [hb, hc, ← pow_succ, Nat.pow_le_pow_iff_right hp.one_lt]
  exact hlt

/-- A descending filtration on A. Terms after the last one are necessarily zero. -/
structure Filtration (A : Type*) [AddCommGroup A] where
  layer : ℕ → AddSubgroup A
  anti : Antitone layer
  first : layer 0 = ⊤
  len : ℕ
  last : layer len = ⊥

namespace Filtration

variable (F : Filtration A)

/-- An additive endomorphism raises the filtration degree by at least r. -/
def Raises (Y : AddMonoid.End A) (r : ℕ) : Prop :=
  ∀ t v, v ∈ F.layer t → Y v ∈ F.layer (t + r)

/-- Deep elements in a suffix are multiples of p in the next term. -/
def Deep (p : ℕ) : Prop :=
  ∀ t v, v ∈ F.layer (t + 3 * (p - 1)) → ∃ w ∈ F.layer (t + 1), p • w = v

/-- The next term is generated by all the images of the current term under S.
For a lower central series these maps are the conjugation differences. -/
def Generated (S : Set (AddMonoid.End A)) : Prop :=
  (∀ U ∈ S, F.Raises U 1) ∧
    ∀ (t : ℕ) (B : AddSubgroup A),
      (∀ U ∈ S, ∀ v ∈ F.layer t, U v ∈ B) → F.layer (t + 1) ≤ B

/-- Equality at a single step in the quotient by a stable subgroup propagates
to the bottom of the filtration. This does not require a bound on widths. -/
theorem le_of_le_sup {S : Set (AddMonoid.End A)} (hg : F.Generated S)
    (H : AddSubgroup A) (hs : ∀ U ∈ S, ∀ v ∈ H, U v ∈ H)
    (i : ℕ) (hi : F.layer i ≤ F.layer (i + 1) ⊔ H) : F.layer i ≤ H := by
  by_cases h : i ≤ F.len
  · induction h using Nat.decreasingInduction with
    | self => rw [F.last]; exact bot_le
    | of_succ i _ ih =>
      have he : F.layer (i + 1) ≤ F.layer (i + 1 + 1) ⊔ H := by
        apply hg.2 i
        intro U hu v hv
        obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp (hi hv)
        rw [map_add]
        exact AddSubgroup.mem_sup.mpr ⟨_, hg.1 U hu _ _ ha, _, hs U hu b hb, rfl⟩
      exact hi.trans (sup_le (ih he) le_rfl)
  · have hh := F.anti (show F.len ≤ i by omega)
    rw [F.last] at hh
    exact hh.trans bot_le

/-- An index bound forces the corresponding depth inclusion. -/
theorem depth_of_card [Finite A] (hp : p.Prime) {m : ℕ} (ha : Nat.card A = p ^ m)
    {S : Set (AddMonoid.End A)} (hg : F.Generated S)
    (t d : ℕ) (H : AddSubgroup A) (hh : H ≤ F.layer t)
    (hs : ∀ U ∈ S, ∀ v ∈ H, U v ∈ H)
    (hb : Nat.card (F.layer t) ≤ Nat.card H * p ^ d) :
    F.layer (t + d) ≤ H := by
  by_contra bad
  let C := fun i : ℕ => F.layer (t + i) ⊔ H
  have hlt (i : ℕ) (hi : i ≤ d) : C (i + 1) < C i := by
    apply lt_of_le_not_ge
    · exact sup_le_sup (F.anti (Nat.le_succ _)) le_rfl
    · intro h
      have hle : F.layer (t + i) ≤ F.layer (t + i + 1) ⊔ H := le_sup_left.trans h
      exact bad ((F.anti (Nat.add_le_add_left hi t)).trans (F.le_of_le_sup hg H hs _ hle))
  have bound (i : ℕ) (hi : i ≤ d + 1) :
      Nat.card (C i) * p ^ i ≤ Nat.card (F.layer t) := by
    induction i with
    | zero =>
      have h0 : C 0 = F.layer t := sup_eq_left.mpr hh
      rw [h0, pow_zero, mul_one]
    | succ i ih =>
      calc
        _ = Nat.card (C (i + 1)) * p * p ^ i := by rw [pow_succ', mul_assoc]
        _ ≤ Nat.card (C i) * p ^ i := Nat.mul_le_mul_right _
          (card_step hp ha (hlt i (by omega)))
        _ ≤ _ := ih (by omega)
  have hfin : Nat.card H * p ^ (d + 1) ≤ Nat.card H * p ^ d := by
    have hc : H ≤ C (d + 1) := le_sup_right
    exact (Nat.mul_le_mul_right _ (AddSubgroup.card_le_of_le hc)).trans
      ((bound _ le_rfl).trans hb)
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left
    ((Nat.pow_lt_pow_iff_right hp.one_lt).mpr (Nat.lt_succ_self d)) Nat.card_pos)) hfin

/-- For every suffix, its term 2p levels deeper is contained in its p-multiples. -/
theorem multiples_depth [Finite A] (hp : p.Prime) {m : ℕ} (ha : Nat.card A = p ^ m)
    {S : Set (AddMonoid.End A)} (hg : F.Generated S)
    (X : AddMonoid.End A) (hx : (1 + X) ^ p = 1) (hk : Nat.card (ker X) ≤ p ^ 2)
    (hs : F.Raises X 0) (t : ℕ) :
    F.layer (t + 2 * p) ≤ multiples p (F.layer t) := by
  apply F.depth_of_card hp ha hg
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_multiples.mp hv
    exact nsmul_mem hw _
  · intro U hu v hv
    obtain ⟨w, hw, rfl⟩ := mem_multiples.mp hv
    rw [map_nsmul]
    exact mem_multiples.mpr ⟨U w, F.anti (Nat.le_succ _) (hg.1 U hu _ _ hw), rfl⟩
  · exact card_stable_le hp X hx hk (F.layer t) (hs t)

theorem deep_of_action [Finite A] (hp : p.Prime) (hp5 : 5 ≤ p)
    {m : ℕ} (ha : Nat.card A = p ^ m)
    {S : Set (AddMonoid.End A)} (hg : F.Generated S)
    (X : AddMonoid.End A) (hx : (1 + X) ^ p = 1) (hk : Nat.card (ker X) ≤ p ^ 2)
    (hs : F.Raises X 0) : F.Deep p := by
  intro t v hv
  have hle : t + 1 + 2 * p ≤ t + 3 * (p - 1) := by omega
  exact mem_multiples.mp (F.multiples_depth hp ha hg X hx hk hs (t + 1) (F.anti hle hv))

theorem raises_pow {Y : AddMonoid.End A} {r : ℕ} (hy : F.Raises Y r) (n : ℕ) :
    F.Raises (Y ^ n) (r * n) := by
  intro t v hv
  induction n with
  | zero =>
    simpa only [pow_zero, AddMonoid.End.one_apply, mul_zero, add_zero] using hv
  | succ n ih =>
    rw [pow_succ', mul_apply, Nat.mul_succ, ← Nat.add_assoc]
    exact hy _ _ ih

/-- Taking a power of 1 + Y preserves the shift of the difference operator. -/
theorem raises_power_difference {Y : AddMonoid.End A} {r : ℕ}
    (hy : F.Raises Y r) (n : ℕ) : F.Raises ((1 + Y) ^ n - 1) r := by
  intro t v hv
  induction n with
  | zero => rw [pow_zero, sub_self, AddMonoid.End.zero_apply]; exact (F.layer _).zero_mem
  | succ n ih =>
    have hv' : ((1 + Y) ^ n) v ∈ F.layer t := by
      have hl := F.anti (Nat.le_add_right t r) ih
      rw [sub_apply, AddMonoid.End.one_apply] at hl
      simpa only [sub_add_cancel] using (F.layer t).add_mem hl hv
    rw [pow_succ', sub_apply, mul_apply, add_apply, AddMonoid.End.one_apply,
      AddMonoid.End.one_apply, add_sub_right_comm]
    exact (F.layer _).add_mem ih (hy _ _ hv')

/-- On each filtered term the difference of the p-th power acts as Yp
up to an error in Yp of the next term. -/
theorem power_congruence (hp : p.Prime) (hd : F.Deep p) {Y : AddMonoid.End A}
    (hy : F.Raises Y 3) (t : ℕ) (v : A) (hv : v ∈ F.layer t) :
    ∃ w ∈ F.layer (t + 1),
      ((1 + Y) ^ p - 1) v = Y (p • v) + Y (p • w) := by
  have hs : ∀ u ∈ F.layer (t + 1), Y u ∈ F.layer (t + 1) :=
    fun u hu => F.anti (Nat.le_add_right (t + 1) 3) (hy _ u hu)
  obtain ⟨w, hw, he⟩ := binomial_action hp Y (F.layer (t + 1)) hs v
    (F.anti (show t + 1 ≤ t + 3 by omega) (hy _ _ hv))
  obtain ⟨z, hz, hez⟩ := hd t _ (F.raises_pow hy (p - 1) t v hv)
  have hlast : (Y ^ p) v = Y (p • z) := by
    rw [hez, ← mul_apply, ← pow_succ', Nat.sub_add_cancel hp.one_le]
  refine ⟨w + z, (F.layer _).add_mem hw hz, ?_⟩
  rw [he, hlast, smul_add, map_add, add_assoc]

/-- Descending induction lifts the congruence to an image inclusion. -/
theorem lift (hp : p.Prime) (hd : F.Deep p) {Y : AddMonoid.End A}
    (hy : F.Raises Y 3) (v : A) :
    ∃ u : A, ((1 + Y) ^ p - 1) u = Y (p • v) := by
  have aux (t : ℕ) (ht : t ≤ F.len) :
      ∀ v ∈ F.layer t, ∃ u : A, ((1 + Y) ^ p - 1) u = Y (p • v) := by
    induction ht using Nat.decreasingInduction with
    | self =>
      intro v hv
      rw [F.last, AddSubgroup.mem_bot] at hv
      exact ⟨0, by simp [hv]⟩
    | of_succ t _ ih =>
      intro v hv
      obtain ⟨w, hw, he⟩ := F.power_congruence hp hd hy t v hv
      obtain ⟨u, hu⟩ := ih w hw
      exact ⟨v - u, by rw [map_sub, he, hu, add_sub_cancel_right]⟩
  exact aux 0 (Nat.zero_le _) v (by rw [F.first]; exact AddSubgroup.mem_top _)

/-- Two applications of the prime-power lift kill p²A under Y. -/
theorem kill_p_sq (hp : p.Prime) (hd : F.Deep p) {Y : AddMonoid.End A}
    (hy : F.Raises Y 3) (hord : (1 + Y) ^ (p ^ 2) = 1) (v : A) :
    Y (p • (p • v)) = 0 := by
  let Z := (1 + Y) ^ p - 1
  have hz : F.Raises Z 3 := F.raises_power_difference hy p
  have hz1 : 1 + Z = (1 + Y) ^ p := by dsimp [Z]; abel
  have hzero : (1 + Z) ^ p = 1 := by
    rw [hz1, ← pow_mul, ← pow_two, hord]
  obtain ⟨w, hw⟩ := F.lift hp hd hy v
  change Z w = Y (p • v) at hw
  obtain ⟨u, hu⟩ := F.lift hp hd hz w
  rw [hzero, sub_self, AddMonoid.End.zero_apply, map_nsmul, hw, ← map_nsmul] at hu
  exact hu.symm

/-- The absolute bound on the additive group from both centralizer estimates. -/
theorem card_le [Finite A] (hp : p.Prime) (hd : F.Deep p)
    (X Y : AddMonoid.End A) (hx : (1 + X) ^ p = 1)
    (hkx : Nat.card (ker X) ≤ p ^ 2) (hy : F.Raises Y 3)
    (hord : (1 + Y) ^ (p ^ 2) = 1) (hky : Nat.card (ker Y) ≤ p ^ 6) :
    Nat.card A ≤ p ^ (4 * p + 6) := by
  let P : AddMonoid.End A := p
  have hk : Nat.card (ker P) ≤ p ^ (2 * p) := by
    rw [← index_range_eq_card_ker]
    exact index_p_le hp X hx hkx
  have hr : image (P ^ 2) ≤ ker Y := by
    rintro _ ⟨v, rfl⟩
    change Y ((P ^ 2) v) = 0
    rw [pow_two, mul_apply]
    exact F.kill_p_sq hp hd hy hord v
  calc
    Nat.card A = Nat.card (ker (P ^ 2)) * Nat.card (image (P ^ 2)) :=
      (AddSubgroup.card_ker_mul_card_range (asHom (P ^ 2))).symm
    _ ≤ (p ^ (2 * p)) ^ 2 * p ^ 6 := Nat.mul_le_mul
      ((card_ker_pow_le _ _).trans (Nat.pow_le_pow_left hk _))
      ((AddSubgroup.card_le_of_le hr).trans hky)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The linear bound for a filtered additive p-group with the two actions. -/
theorem linear_bound [Finite A] (hp : p.Prime) (hp5 : 5 ≤ p)
    {m : ℕ} (ha : Nat.card A = p ^ m)
    {S : Set (AddMonoid.End A)} (hg : F.Generated S)
    (X Y : AddMonoid.End A) (hx : (1 + X) ^ p = 1)
    (hkx : Nat.card (ker X) ≤ p ^ 2) (hs : F.Raises X 0)
    (hy : F.Raises Y 3) (hord : (1 + Y) ^ (p ^ 2) = 1)
    (hky : Nat.card (ker Y) ≤ p ^ 6) :
    m ≤ 4 * p + 6 := by
  have hd := F.deep_of_action hp hp5 ha hg X hx hkx hs
  have h := F.card_le hp hd X Y hx hkx hy hord hky
  rwa [ha, Nat.pow_le_pow_iff_right hp.one_lt] at h

/-- A generated filtration vanishes by the logarithm of the order. -/
theorem vanishes [Finite A] (hp : p.Prime) {m : ℕ} (ha : Nat.card A = p ^ m)
    {S : Set (AddMonoid.End A)} (hg : F.Generated S) :
    F.layer m = ⊥ := by
  have h := F.depth_of_card hp ha hg 0 m ⊥ bot_le
    (by
      intro U _ v hv
      rw [AddSubgroup.mem_bot] at hv ⊢
      rw [hv, map_zero])
    (by rw [F.first, AddSubgroup.card_top, AddSubgroup.card_bot, one_mul, ha])
  rw [zero_add] at h
  exact le_bot_iff.mp h

/-- A nonzero layer at the last index of a half-length section bounds j. -/
theorem class_bound [Finite A] (hp : p.Prime) (hp5 : 5 ≤ p)
    {m : ℕ} (ha : Nat.card A = p ^ m)
    {S : Set (AddMonoid.End A)} (hg : F.Generated S)
    (X Y : AddMonoid.End A) (hx : (1 + X) ^ p = 1)
    (hkx : Nat.card (ker X) ≤ p ^ 2) (hs : F.Raises X 0)
    (hy : F.Raises Y 3) (hord : (1 + Y) ^ (p ^ 2) = 1)
    (hky : Nat.card (ker Y) ≤ p ^ 6) {j : ℕ} (hj : F.layer ((j - 1) / 2) ≠ ⊥) :
    j ≤ 8 * p + 12 := by
  have hb := F.linear_bound hp hp5 ha hg X Y hx hkx hs hy hord hky
  have hlt : (j - 1) / 2 < m := by
    by_contra! h
    exact hj (le_bot_iff.mp ((F.anti h).trans (F.vanishes hp ha hg).le))
  omega

end Filtration

end Kourovka1489.Power
