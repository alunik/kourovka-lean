import K914.PairDefs
import K914.ChartBase

/-! Prime support of additive operators, computed modulo the π-elements. -/
set_option autoImplicit false
namespace K914.PairOps
universe u
variable {R : Type u} [AddCommGroup R] {π : Set ℕ} {x y : R}
variable {f g t : AddMonoid.End R}

def AddPi (π : Set ℕ) (x : R) : Prop :=
  IsOfFinAddOrder x ∧ ∀ q : ℕ, q.Prime → q ∣ addOrderOf x → q ∈ π

def Supported (π : Set ℕ) (f : AddMonoid.End R) : Prop := ∀ x : R, AddPi π (f x)

theorem addPi_iff (π : Set ℕ) (x : R) :
    AddPi π x ↔ PiElem π (Multiplicative.ofAdd x) := Iff.rfl

theorem AddPi.of_multiple {n : ℕ} (hn : 0 < n) (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ π)
    (h : n • x = 0) : AddPi π x :=
  ⟨isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, h⟩,
    fun q hq hdiv => hs q hq (hdiv.trans (addOrderOf_dvd_of_nsmul_eq_zero h))⟩

theorem addPi_zero (π : Set ℕ) (R : Type u) [AddCommGroup R] : AddPi π (0 : R) :=
  (addPi_iff π _).mpr (piElem_one _ _)

theorem AddPi.add (hx : AddPi π x) (hy : AddPi π y) : AddPi π (x+y) :=
  (addPi_iff π _).mpr (((addPi_iff π _).mp hx).mul ((addPi_iff π _).mp hy) (Commute.all _ _))

theorem AddPi.neg (hx : AddPi π x) : AddPi π (-x) :=
  ⟨hx.1.neg, fun q hq hd => hx.2 q hq (by rwa [addOrderOf_neg] at hd)⟩

theorem AddPi.nsmul (hx : AddPi π x) (n : ℕ) : AddPi π (n • x) :=
  (addPi_iff π _).mpr (((addPi_iff π _).mp hx).pow n)

theorem AddPi.map (hx : AddPi π x) (f : AddMonoid.End R) : AddPi π (f x) := by
  apply AddPi.of_multiple hx.1.addOrderOf_pos hx.2
  rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

theorem AddPi.of_nsmul {n : ℕ} (hn : 0 < n)
    (hprime : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ π) (h : AddPi π (n • x)) : AddPi π x := by
  refine AddPi.of_multiple (Nat.mul_pos h.1.addOrderOf_pos hn) ?_ ?_
  · intro q hq hd
    exact (hq.dvd_mul.mp hd).elim (h.2 _ hq) (hprime _ hq)
  · rw [mul_smul, addOrderOf_nsmul_eq_zero]

theorem Supported.mul_right (hf : Supported π f) (g : AddMonoid.End R) :
    Supported π (f * g) := fun x => hf (g x)

theorem Supported.mul_left (hf : Supported π f) (g : AddMonoid.End R) :
    Supported π (g * f) := fun x => (hf x).map g

theorem Supported.sub (hf : Supported π f) (hg : Supported π g) :
    Supported π (f - g) := by
  intro x
  change AddPi π (f x - g x)
  rw [sub_eq_add_neg]
  exact (hf x).add (hg x).neg

theorem supported_zero (π : Set ℕ) (R : Type u) [AddCommGroup R] :
    Supported π (0 : AddMonoid.End R) := fun _ => addPi_zero π R

theorem Supported.neg (hf : Supported π f) : Supported π (-f) :=
  fun x => (hf x).neg

theorem Supported.vanish {σ : Set ℕ} (hf : Supported π f)
    (hd : Disjoint π σ) (hx : AddPi σ x) : f x = 0 := by
  exact ((addPi_iff _ _).mp (hf x)).eq_one_of_disjoint
    ((addPi_iff _ _).mp (hx.map f)) hd

theorem delta_of_delta {n : ℕ} (hn : 0 < n)
    (hprime : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ π)
    (hf : f ^ n = 1) (hx : AddPi π ((f - 1) ((f - 1) x))) :
    AddPi π ((f - 1) x) := by
  let d := f x - x
  have hd : AddPi π (f d - d) := hx
  have haux (i : ℕ) : AddPi π ((f ^ i) x - x - i • d) := by
    induction i with
    | zero =>
      simp only [pow_zero, AddMonoid.End.one_apply, sub_self, zero_smul]
      exact addPi_zero π R
    | succ i ih =>
      have he := (ih.map f).add (hd.nsmul i)
      rw [pow_succ']
      change AddPi π (f ((f ^ i) x) - x - (i + 1) • d)
      rw [show f ((f ^ i) x) - x - (i+1) • d =
        f ((f ^ i) x - x - i • d) + i • (f d - d) by
          rw [map_sub, map_sub, map_nsmul, smul_sub i (f d) d, succ_nsmul]
          dsimp only [d]
          abel]
      exact he
  have h := haux n
  rw [hf, AddMonoid.End.one_apply, sub_self, zero_sub] at h
  have h' := h.neg
  rw [neg_neg] at h'
  exact AddPi.of_nsmul hn hprime h'

theorem drop_delta {n : ℕ} (hn : 0 < n)
    (hprime : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ π)
    (hf : f ^ n = 1) (h : Supported π ((f - 1) * ((f - 1) * t))) :
    Supported π ((f - 1) * t) :=
  fun x => delta_of_delta (x := t x) hn hprime hf (h x)

/-- Nilpotent mixed differences of finite-order transformations introduce no new primes. -/
theorem supported_mixed {m n : ℕ}
    (hm : 0 < m) (hmπ : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ π) (hf : f ^ m = 1)
    (hn : 0 < n) (hnπ : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ π) (hg : g ^ n = 1)
    (hfg : Commute f g)
    (hnil : ∃ k : ℕ, ((f-1)*(g-1)) ^ k = 0) :
    Supported π ((f-1)*(g-1)) := by
  have hc : Commute (f-1) (g-1) :=
    (hfg.sub_left (Commute.one_left g)).sub_right (Commute.one_right _)
  let L := (f-1)*(g-1)
  have step (t : AddMonoid.End R) (h : Supported π (L * (L * t))) :
      Supported π (L * t) := by
    change Supported π ((f-1)*(g-1)*((f-1)*(g-1)*t)) at h
    simp only [mul_assoc] at h
    rw [hc.symm.left_comm] at h
    have h' := drop_delta hm hmπ hf h
    rw [hc.left_comm, hc.left_comm] at h'
    have h'' := drop_delta hn hnπ hg h'
    change Supported π ((f-1)*(g-1)*t)
    rw [mul_assoc, hc.left_comm]
    exact h''
  obtain ⟨k, hk⟩ := hnil
  have top : Supported π (L ^ (k+1)) := by
    rw [pow_succ, show L ^ k = 0 from hk, zero_mul]
    exact supported_zero π R
  have reduce (i : ℕ) (hi : Supported π (L ^ (i+1))) : Supported π L := by
    induction i with
    | zero => simpa only [zero_add, pow_one] using hi
    | succ i ih =>
      apply ih
      rw [pow_succ']
      apply step
      rw [← pow_succ', ← pow_succ']
      exact hi
  exact reduce k top

end K914.PairOps

