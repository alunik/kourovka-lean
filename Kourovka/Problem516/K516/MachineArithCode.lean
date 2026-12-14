import K516.MachineBridge

/-!
A finite register program uses just the registers mentioned by its instructions,
together with the input register 0. We encode their values as prime exponents.
-/

noncomputable section
namespace K516.Counter.Arith

variable {Q : Type}

def reg : Op Q → ℕ
  | .inc i _ | .dec i _ _ => i
  | .halt | .jump _ => 0

def base (i : ℕ) := Nat.nth Nat.Prime i

theorem prime (i : ℕ) : Nat.Prime (base i) := Nat.prime_nth_prime i

def modulus (o : Op Q) := base (reg o)

theorem mod_pos (o : Op Q) : 0 < modulus o := (prime _).pos

variable (P : HardProgram) [Fintype P.Q]

def used : Finset ℕ := insert 0 (Finset.univ.image (fun q => reg (P.p q)))

theorem mem_used (q : P.Q) : reg (P.p q) ∈ used P :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)

def data (s : Mem) : ℕ := ∏ i ∈ used P, base i ^ s i

@[simp] theorem data_zero : data P (fun _ => 0) = 1 := by simp [data]

theorem data_init (n : ℕ) : data P (init n) = base 0 ^ n := by
  unfold data
  rw [Finset.prod_eq_single 0]
  · simp [init]
  · intro i _ hi
    simp [init, hi]
  · simp [used]

theorem data_up (s : Mem) {i : ℕ} (hi : i ∈ used P) :
    data P (up s i) = base i * data P s := by
  unfold data
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ (fun j => base j ^ s j) hi]
  have he : (∏ j ∈ (used P).erase i, base j ^ up s i j) =
      ∏ j ∈ (used P).erase i, base j ^ s j := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [up, put_other (Finset.mem_erase.mp hj).1]
  rw [he]
  simp only [up, put_self, pow_succ]
  ring

theorem data_down (s : Mem) {i : ℕ} (hi : i ∈ used P) (h : s i ≠ 0) :
    data P s = base i * data P (down s i) := by
  simpa only [restore s i h] using data_up P (down s i) hi

theorem data_mod_ne (s : Mem) {i : ℕ} (h : s i = 0) : data P s % base i ≠ 0 := by
  intro he
  have hd : base i ∣ data P s := Nat.dvd_of_mod_eq_zero he
  unfold data at hd
  obtain ⟨j, -, hj⟩ := ((prime i).prime.dvd_finsetProd_iff _).mp hd
  have hij := (Nat.prime_dvd_prime_iff_eq (prime i) (prime j)).mp ((prime i).dvd_of_dvd_pow hj)
  have e : i = j := Nat.nth_injective Nat.infinite_setOfPred_prime hij
  subst j
  rw [h, pow_zero] at hj
  exact (prime i).not_dvd_one hj

/-- One instruction on a quotient code. The register values need not be decoded. -/
def forward (o : Op Q) (v : ℕ) : Option (Q × ℕ) :=
  match o with
  | .halt => none
  | .jump q => some (q, v)
  | .inc i q => some (q, base i * v)
  | .dec i z q => if v % base i = 0 then some (q, v / base i) else some (z, v)

theorem forward_step {o : Op P.Q} (hi : reg o ∈ used P) {s : Mem} {y : P.Q × Mem}
    (h : o.step s y) : forward o (data P s) = some (y.1, data P y.2) := by
  cases o with
  | halt => cases h
  | jump q =>
    change y = (q, s) at h
    rw [h]
    rfl
  | inc i q =>
    change y = (q, up s i) at h
    rw [h]
    simp only [forward, data_up P s (i := i) hi]
  | dec i z q =>
    change y = if s i = 0 then (z, s) else (q, down s i) at h
    rw [h]
    by_cases he : s i = 0
    · simp only [forward, ite_eq_left he, ite_eq_right (data_mod_ne P s he)]
    · rw [ite_eq_right he]
      have hv := data_down P s (i := i) hi he
      have hd : base i ∣ data P s := ⟨_, hv⟩
      rw [forward, ite_eq_left (Nat.mod_eq_zero_of_dvd hd), hv, Nat.mul_div_cancel_left _ (prime i).pos]

/-- The residue determines both the destination label and the affine formula
for the new quotient. An inactive instruction contributes no rule. -/
def branch (q : Q) (o : Op Q) (r : ℕ) : Q × ℕ × ℕ :=
  match o with
  | .halt => (q, 0, 1)
  | .jump j => (j, r, base 0)
  | .inc i j => (j, base i * r, base i * base i)
  | .dec i z j => if r = 0 then (j, 0, 1) else (z, r, base i)

theorem branch_pos (q : Q) (o : Op Q) (r : ℕ) : 0 < (branch q o r).2.2 := by
  cases o with
  | halt => exact Nat.one_pos
  | jump j => exact (prime 0).pos
  | inc i j => exact Nat.mul_pos (prime i).pos (prime i).pos
  | dec i z j =>
    simp only [branch]
    split
    · exact Nat.one_pos
    · exact (prime i).pos

theorem branch_forward (q : Q) (o : Op Q) (v : ℕ) (h : o ≠ .halt) :
    let d := branch q o (v % modulus o)
    some (d.1, d.2.1 + d.2.2 * (v / modulus o)) = forward o v := by
  cases o with
  | halt => exact (h rfl).elim
  | jump j => simp [branch, forward, modulus, reg, Nat.mod_add_div]
  | inc i j =>
    simp only [branch, forward, modulus, reg]
    rw [mul_assoc, ← mul_add, Nat.mod_add_div]
  | dec i z j =>
    by_cases he : v % base i = 0
    · simp [branch, forward, modulus, reg, he]
    · simp [branch, forward, modulus, reg, he, Nat.mod_add_div]

end K516.Counter.Arith

