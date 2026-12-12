import Roman.Words

/-!
Separation of sparse translates.  A coefficient which disappears into the next
tail already belongs to every tail, provided the gap is sufficiently large.
-/

namespace Roman.Marker

variable {G : Type*} [Group G]

def shift (t : G) (i : ℤ) : MulAut G := MulAut.conj (t ^ i)

@[simp] theorem shift_zero (t x : G) : shift t 0 x = x := by
  simp [shift]

theorem shift_shift (t : G) (i j : ℤ) (x : G) :
    shift t i (shift t j x) = shift t (i+j) x := by
  simp [shift, zpow_add]

def tail (a t : G) (n : ℤ) : Subgroup G :=
  Subgroup.closure {x | ∃ i : ℤ, n ≤ i ∧ shift t i a = x}

def Deep (a t : G) (x : G) : Prop := ∀ n : ℤ, x ∈ tail a t n

variable {a t x y : G} {i j n : ℤ}

theorem shifted_mem (h : n ≤ i) : shift t i a ∈ tail a t n :=
  Subgroup.subset_closure ⟨i, h, rfl⟩

theorem tail_le (h : i ≤ j) : tail a t j ≤ tail a t i := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨r, hr, rfl⟩
  exact shifted_mem (h.trans hr)

theorem shift_mem (hx : x ∈ tail a t n) (i : ℤ) :
    shift t i x ∈ tail a t (i + n) := by
  unfold tail at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    rw [shift_shift]
    exact shifted_mem (by omega)
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂
  | inv _ _ h => rw [map_inv]; exact Subgroup.inv_mem _ h

theorem Deep.shifted (hx : Deep a t x) (i : ℤ) : Deep a t (shift t i x) := by
  intro n
  have h := shift_mem (hx (n-i)) i
  rwa [show i + (n-i) = n by omega] at h

theorem Deep.mul (hx : Deep a t x) (hy : Deep a t y) : Deep a t (x * y) :=
  fun n => (tail a t n).mul_mem (hx n) (hy n)

theorem Deep.inv (hx : Deep a t x) : Deep a t x⁻¹ :=
  fun n => (tail a t n).inv_mem (hx n)

def Spaced (a t : G) (M : ℕ) : Prop :=
  ∀ c : ℤ, -20 ≤ c → c ≤ 20 → a ^ c ∈ tail a t M → Deep a t (a ^ c)

theorem exists_spacing (a t : G) : ∃ M : ℕ, 0 < M ∧ Spaced a t M := by
  classical
  have h : ∀ c : ℤ, ∃ N : ℕ, a ^ c ∈ tail a t N → Deep a t (a ^ c) := by
    intro c
    by_cases hc : Deep a t (a ^ c)
    · exact ⟨0, fun _ => hc⟩
    unfold Deep at hc
    push Not at hc
    obtain ⟨n, hn⟩ := hc
    exact ⟨n.toNat, fun hx => (hn (tail_le (by omega) hx)).elim⟩
  choose N hN using h
  obtain ⟨B,hB⟩ := ((Set.finite_Icc (-20 : ℤ) 20).image N).bddAbove
  refine ⟨B+1, by omega, ?_⟩
  intro c h₁ h₂ hc
  have hb : N c ≤ B := hB ⟨c, ⟨h₁,h₂⟩, rfl⟩
  exact hN c (tail_le (by omega) hc)

theorem Spaced.at_site {M : ℕ} (h : Spaced a t M) (i c : ℤ)
    (h₁ : -20 ≤ c) (h₂ : c ≤ 20)
    (hx : shift t (M * i) a ^ c ∈ tail a t (M * (i+1))) :
    Deep a t (shift t (M * i) a ^ c) := by
  have hs := shift_mem hx (-(M * i))
  rw [map_zpow, shift_shift, neg_add_cancel, shift_zero,
      show -(M * i) + M * (i+1) = (M : ℤ) by ring] at hs
  rw [← map_zpow]
  exact (h c h₁ h₂ hs).shifted _

variable {A : Subgroup G} [A.Normal] [IsMulCommutative A]

omit [IsMulCommutative A] in
theorem tail_le_group (ha : a ∈ A) (t : G) (n : ℤ) : tail a t n ≤ A := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, _, rfl⟩
  exact Subgroup.Normal.conj_mem a ha _

theorem ab_comm {A : Subgroup G} [IsMulCommutative A] (hx : x ∈ A) (hy : y ∈ A) :
    Commute x y := by
  exact congrArg Subtype.val (mul_comm' (⟨x,hx⟩ : A) (⟨y,hy⟩ : A))

def Positive (a t : G) : Subgroup G :=
  Subgroup.closure {x | ∃ n : ℕ, 0 < n ∧ t ^ n * a * (t ^ n)⁻¹ = x}

theorem tail_one_le (a t : G) : tail a t 1 ≤ Positive a t := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, hi, rfl⟩
  apply Subgroup.subset_closure
  refine ⟨i.toNat, by omega, ?_⟩
  rw [← zpow_natCast, show (i.toNat : ℤ) = i by omega]
  rfl

omit [A.Normal] in
theorem height_zero (ha : a ∈ A) (hp : a ∉ Positive a t) {k : ℤ} (hk : t ^ k ∈ A) :
    k = 0 := by
  have hpos : ∀ j : ℤ, 0 < j → t ^ j ∉ A := by
    intro j hj ht
    apply hp
    apply tail_one_le
    have e : shift t j a = a := by
      change t ^ j * a * _ = _
      rw [(ab_comm ht ha).eq, mul_inv_cancel_right]
    have h := shifted_mem (a := a) (t := t) (n := 1) (i := j) (by omega)
    rwa [e] at h
  rcases lt_trichotomy k 0 with hn|hz|hp'
  · exact (hpos (-k) (by omega) (by rw [zpow_neg]; exact A.inv_mem hk)).elim
  · exact hz
  · exact (hpos k hp' hk).elim

end Roman.Marker

/-! Cut off a word below the site i.  Consecutive cutoffs differ by precisely
the collected power at i. This gives an induction on sites without sorting
the list of letters. -/

namespace Roman.Marker

variable {G : Type*} [Group G]

structure Track (a t : G) (M : ℕ) (x : G) (L : ℤ) (c : ℤ → ℤ) : Prop where
  bound : ∀ i, -L ≤ c i ∧ c i ≤ L
  cut : ∃ f : ℤ → G, (∃ n, ∀ i ≤ n, f i = x) ∧
    (∀ i, f i ∈ tail a t (M * i)) ∧
    ∀ i, f i = shift t (M * i) a ^ c i * f (i+1)

variable {a t x y : G} {M : ℕ} {L D : ℤ} {c d : ℤ → ℤ}

def point (k i : ℤ) : ℤ := if i = k then 1 else 0

theorem Track.one (a t : G) (M : ℕ) : Track a t M 1 0 (fun _ => 0) :=
  ⟨fun _ => by simp, fun _ => 1, ⟨0, fun _ _ => rfl⟩, fun _ => Subgroup.one_mem _,
    fun _ => by simp⟩

theorem Track.site (a t : G) (M : ℕ) (k : ℤ) :
    Track a t M (shift t (M*k) a) 1 (point k) := by
  refine ⟨fun i => by unfold point; split <;> omega, ?_⟩
  refine ⟨fun i => if i ≤ k then shift t (M*k) a else 1, ⟨k, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp only [ite_eq_left hi]
  · intro i
    by_cases h : i ≤ k
    · simp only [ite_eq_left h]
      exact shifted_mem (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg M))
    · simp only [ite_eq_right h]
      exact Subgroup.one_mem _
  · intro i
    by_cases h : i = k
    · subst i
      simp [point]
    have he : i+1 ≤ k ↔ i ≤ k := by omega
    simp [point, h, he]

variable {A : Subgroup G} [A.Normal] [IsMulCommutative A]

omit [IsMulCommutative A] in
theorem Track.mem (hx : Track a t M x L c) (ha : a ∈ A) : x ∈ A := by
  obtain ⟨f, ⟨n, hn⟩, hf, _⟩ := hx.cut
  rw [← hn n le_rfl]
  exact tail_le_group ha _ _ (hf _)

theorem Track.mul (hx : Track a t M x L c) (ha : a ∈ A)
    (hy : Track a t M y D d) : Track a t M (x*y) (L+D) (fun i => c i + d i) := by
  refine ⟨fun i => by have := hx.bound i; have := hy.bound i; omega, ?_⟩
  obtain ⟨f, ⟨n, hn⟩, hf, ff⟩ := hx.cut
  obtain ⟨g, ⟨m, hm⟩, hg, gg⟩ := hy.cut
  refine ⟨fun i => f i * g i, ⟨min n m, ?_⟩,
    fun i => Subgroup.mul_mem _ (hf i) (hg i), ?_⟩
  · intro i hi
    simp only [hn i (by omega), hm i (by omega)]
  · intro i
    have hc := ab_comm (tail_le_group ha _ _ (hf (i+1)))
      (A.zpow_mem (show shift t (M*i) a ∈ A from Subgroup.Normal.conj_mem a ha _) (d i))
    simp only [ff i, gg i, zpow_add, mul_assoc]
    rw [hc.left_comm]

theorem Track.inv (hx : Track a t M x L c) (ha : a ∈ A) :
    Track a t M x⁻¹ L (fun i => -c i) := by
  refine ⟨fun i => by have := hx.bound i; omega, ?_⟩
  obtain ⟨f, ⟨n, hn⟩, hf, ff⟩ := hx.cut
  refine ⟨fun i => (f i)⁻¹, ⟨n, fun i hi => by simp only [hn i hi]⟩,
    fun i => Subgroup.inv_mem _ (hf i), ?_⟩
  intro i
  simp only [ff i, mul_inv_rev, zpow_neg]
  exact (ab_comm (A.inv_mem (tail_le_group ha _ _ (hf (i+1))))
    (A.inv_mem (A.zpow_mem (show shift t (M*i) a ∈ A from Subgroup.Normal.conj_mem a ha _)
      (c i)))).eq

theorem Track.separate (hx : Track a t M 1 L c) (hL : L ≤ 20) (hM : Spaced a t M)
    (hp : a ∉ Positive a t) (k : ℤ) : c k ≠ 1 ∧ c k ≠ -1 := by
  obtain ⟨f, ⟨n, hn⟩, hf, ff⟩ := hx.cut
  have strip (i : ℤ) (h : Deep a t (f i)) :
      Deep a t (shift t (M*i) a ^ c i) := by
    have hc := hx.bound i
    apply hM.at_site i (c i) (by omega) (by omega)
    apply ((tail a t (M*(i+1))).mul_mem_cancel_right (hf (i+1))).mp
    rw [← ff]
    exact h _
  have pass (u : ℕ) : Deep a t (f (n + u)) := by
    induction u with
    | zero =>
      rw [Nat.cast_zero, add_zero, hn n le_rfl]
      exact fun _ => Subgroup.one_mem _
    | succ u ih =>
      have h := (strip _ ih).inv.mul ih
      rw [ff (n + u), inv_mul_cancel_left] at h
      simpa only [Nat.cast_succ, ← add_assoc] using h
  have hk : Deep a t (f k) := by
    by_cases h : k ≤ n
    · rw [hn k h]
      exact fun _ => Subgroup.one_mem _
    have e : n + ((k - n).toNat : ℤ) = k := by omega
    exact e ▸ pass (k-n).toNat
  have hs := (strip k hk).shifted (-(M*k))
  rw [map_zpow, shift_shift, neg_add_cancel, shift_zero] at hs
  constructor
  · intro he
    rw [he, zpow_one] at hs
    exact hp (tail_one_le _ _ (hs 1))
  · intro he
    rw [he, zpow_neg_one] at hs
    exact hp (tail_one_le _ _ ((tail a t 1).inv_mem_iff.mp (hs 1)))

end Roman.Marker
