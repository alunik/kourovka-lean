import Mathlib

/-! Periodic monomials for the exponent matrix of the example. -/

namespace K55.Unipotent

lemma finite_period {α : Type*} {f : α → α} {s : Set α} (hs : s.Finite)
    (hf : Set.MapsTo f s s) (hi : Set.InjOn f s) {x : α} (hx : x ∈ s) :
    ∃ n : ℕ, 0 < n ∧ f^[n] x = x := by
  let : Finite s := hs.to_subtype
  have hinj : Function.Injective (hf.restrict f s s) := by
    intro a b e
    exact Subtype.ext (hi a.property b.property (congrArg Subtype.val e))
  obtain ⟨n, hn, he⟩ := hinj.mem_periodicPts ⟨x, hx⟩
  refine ⟨n, hn, ?_⟩
  have h := he.eq
  rw [hf.iterate_restrict] at h
  exact congrArg Subtype.val h

variable {K : Type*} [Field K]

def monomial (p : K × K) : K × K := (p.1^2*p.2,p.1*p.2)

lemma monomial_injOn {s : Set (K × K)} (hne : ∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    Set.InjOn monomial s := by
  rintro ⟨x,y⟩ hp ⟨a,b⟩ _ h
  obtain ⟨hx,hy⟩ := hne _ hp
  have h1 : x^2*y = a^2*b := congrArg Prod.fst h
  have h2 : x*y = a*b := congrArg Prod.snd h
  rw [pow_two, pow_two, mul_assoc, mul_assoc, ← h2] at h1
  have ha : x = a := mul_right_cancel₀ (mul_ne_zero hx hy) h1
  subst a
  exact Prod.ext rfl (mul_left_cancel₀ hx h2)

private lemma iterate_formula (x y : K) (n : ℕ) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ (b+c)*c = b*b + 1 ∧
      monomial^[n+1] (x,y) = (x^(b+c) * y^b, x^b * y^c) := by
  induction n with
  | zero => exact ⟨1,1,by decide,by decide,by decide,by simp [monomial]⟩
  | succ n ih =>
    obtain ⟨b,c,hb,hc,hd,he⟩ := ih
    refine ⟨b+c+b,b+c,by omega,by omega,?_,?_⟩
    · nlinarith
    · rw [Function.iterate_succ_apply' monomial (n+1), he]
      apply Prod.ext <;> simp [monomial, pow_add] <;> ring

private lemma trace_identity (x y : K) (a b c : ℕ) (hd : a*c = b*b+1)
    (hx : x^a * y^b = x) (hy : x^b * y^c = y) : x^(a+c) = x^2 := by
  have hc : x^c = x * y^b := by
    calc
      x^c = (x^a * y^b)^c := congrArg (· ^ c) hx.symm
      _ = x * (x^b * y^c)^b := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          hd, pow_succ', Nat.mul_comm b c, mul_assoc]
      _ = x * y^b := by rw [hy]
  rw [pow_add, hc, mul_left_comm, hx, pow_two]

theorem monomial_torsion {p : K × K} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    {n : ℕ} (hn : 0 < n) (he : monomial^[n] p = p) :
    ∃ k : ℕ, 0 < k ∧ p.1^k = 1 ∧ p.2^k = 1 := by
  rcases p with ⟨x,y⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨b,c,hb,hc,hd,h⟩ := iterate_formula x y n
    rw [h] at he
    obtain ⟨e,f⟩ := Prod.mk.inj he
    have h1 := trace_identity x y (b+c) b c hd e f
    have h2 := trace_identity y x c b (b+c) (by rwa [Nat.mul_comm c])
      ((mul_comm ..).trans f) ((mul_comm ..).trans e)
    let k := b+c+c-2
    refine ⟨k, by unfold k; omega, ?_, ?_⟩
    · apply mul_right_cancel₀ (pow_ne_zero 2 hx)
      change x^k * x^2 = 1 * x^2
      rw [← pow_add, show k+2 = b+c+c by unfold k; omega, h1, one_mul]
    · apply mul_right_cancel₀ (pow_ne_zero 2 hy)
      change y^k * y^2 = 1 * y^2
      rw [← pow_add, show k+2 = c+(b+c) by unfold k; omega, h2, one_mul]

end K55.Unipotent
