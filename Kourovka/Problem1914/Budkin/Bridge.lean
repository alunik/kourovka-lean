import Budkin.Base
import Budkin.QV

namespace Budkin

/-- Sylow subgroups for all primes, with their induced group structures. -/
def syls (A : Type) [Group A] : Cl :=
  {B | ∃ p : ℕ, p.Prime ∧ ∃ S : Sylow p A, B = GrpCat.of S}

namespace Bridge

variable {p : ℕ} (P : Sylow p G) (hp : p.Prime)

/-- A coordinate need only multiply correctly on the left by x to detect the prime
of a nontrivial image. This lets us inspect coordinates in successive kernels. -/
private theorem detect {M : Type} [Group M] {r : ℕ} (hr : r.Prime)
    (x : P) (f : G → M) (f1 : f 1 = 1) (fm : ∀ y, f (x.val * y) = f x.val * f y)
    (fr : (f x.val) ^ r = 1) (hne : f x.val ≠ 1) (hprime : p.Prime) : p = r := by
  have powers (n : ℕ) : f (x.val ^ n) = f x.val ^ n := by
    induction n with
    | zero => simpa using f1
    | succ n ih => rw [pow_succ', pow_succ', fm, ih]
  obtain ⟨n, hn⟩ := P.isPGroup x
  have hx : x.val ^ p ^ n = 1 := congrArg Subtype.val hn
  have he : f x.val ^ p ^ n = 1 := by rw [← powers, hx, f1]
  have hd := orderOf_dvd_of_pow_eq_one he
  let : Fact r.Prime := ⟨hr⟩
  rw [orderOf_eq_prime fr hne] at hd
  exact ((Nat.prime_dvd_prime_iff_eq hr hprime).mp (hr.dvd_of_dvd_pow hd)).symm

private theorem charPow {r : ℕ} (x : ZMod r) :
    (Multiplicative.ofAdd x) ^ r = 1 := by
  change r • x = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private def shift (g : G) : Multiplicative C := Multiplicative.ofAdd g.t
private def uCoord (i : C) (g : G) : H := ⟨g.u i, 0, 0⟩
private def hCoord (i : C) (g : G) : H := g.h i
private def vCoord (i : C) (g : G) : Multiplicative E := Multiplicative.ofAdd (g.v i)

private theorem uCoord_mul (i : C) (g : G) (ht : g.t = 0) (y : G) :
    uCoord i (g*y) = uCoord i g * uCoord i y := by
  apply H.ext <;> simp [uCoord, ht]

private theorem hCoord_mul (i : C) (g : G) (ht : g.t = 0) (y : G) :
    hCoord i (g*y) = hCoord i g * hCoord i y := by
  simp [hCoord, ht]

private theorem vCoord_mul (i : C) (g : G) (ht : g.t = 0) (hu : g.u i = 0) (y : G) :
    vCoord i (g*y) = vCoord i g * vCoord i y := by
  change (g*y).v i = g.v i + y.v i
  simp [ht, hu]

include hp in
private theorem shift_eq (h : p ≠ 3) (x : P) : x.val.t = 0 := by
  by_contra hn
  exact h (detect P (r := 3) (by decide) x shift rfl (fun _ => rfl)
    (charPow x.val.t) hn hp)

include hp in
private theorem uCoord_eq (h : p ≠ 5) (x : P) (ht : x.val.t = 0) (i : C) :
    x.val.u i = 0 := by
  by_contra hn
  exact h (detect P (r := 5) (by decide) x (uCoord i) rfl (uCoord_mul i _ ht)
    (hpow _) (fun e => hn (congrArg H.x e)) hp)

end Bridge

open Bridge

/-- Every nonidentity element of a Sylow subgroup is separated by one of
the three displayed groups. Trivial Sylow subgroups are covered as well. -/
theorem bridge : syls G ⊆ q
    ({GrpCat.of H, GrpCat.of (Multiplicative (ZMod 3)),
      GrpCat.of (Multiplicative (ZMod 11))} : Cl) := by
  rintro _ ⟨p, hp, P, rfl⟩
  apply q_sep
  intro x hx
  by_contra h
  have ht : x.val.t = 0 := by
    by_contra hn
    let f : P →* Multiplicative C :=
      { toFun := fun y => shift y.val
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    exact h ⟨GrpCat.of (Multiplicative C), by simp, f, hn⟩
  have hu (i : C) : x.val.u i = 0 := by
    by_cases h5 : p = 5
    · have h3 : p ≠ 3 := by simp [h5]
      let f : P →* H :=
        { toFun := fun y => uCoord i y.val
          map_one' := rfl
          map_mul' := fun a b => uCoord_mul i _ (shift_eq P hp h3 a) b.val }
      by_contra hn
      exact h ⟨GrpCat.of H, by simp, f, fun e => hn (congrArg H.x e)⟩
    · exact uCoord_eq P hp h5 x ht i
  have hh (i : C) : x.val.h i = 1 := by
    by_contra hn
    have h5 := detect P (r := 5) (by decide) x (hCoord i) rfl (hCoord_mul i _ ht)
      (hpow _) hn hp
    have h3 : p ≠ 3 := by simp [h5]
    let f : P →* H :=
      { toFun := fun y => hCoord i y.val
        map_one' := rfl
        map_mul' := fun a b => hCoord_mul i _ (shift_eq P hp h3 a) b.val }
    exact h ⟨GrpCat.of H, by simp, f, hn⟩
  have hv (i : C) : x.val.v i = 0 := by
    by_contra hn
    have h11 := detect P (r := 11) (by decide) x (vCoord i) rfl
      (vCoord_mul i _ ht (hu i)) (charPow (x.val.v i)) hn hp
    have h3 : p ≠ 3 := by simp [h11]
    have h5 : p ≠ 5 := by simp [h11]
    let f : P →* Multiplicative E :=
      { toFun := fun y => vCoord i y.val
        map_one' := rfl
        map_mul' := fun a b => vCoord_mul i _ (shift_eq P hp h3 a)
          (uCoord_eq P hp h5 a (shift_eq P hp h3 a) i) b.val }
    exact h ⟨GrpCat.of (Multiplicative E), by simp, f, hn⟩
  exact hx (Subtype.ext (G.ext (funext hv) (funext hu) (funext hh) ht))

end Budkin

