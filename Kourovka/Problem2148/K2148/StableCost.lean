import K2148.Pants
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stable handle costs on the abelianization of the group of sequences.
The kernel of the map into this abelianization has uniformly bounded
commutator length. Its contribution is absorbed by the additive constant. -/
namespace K2148.Stable
noncomputable section
variable {G : Type} [Group G]

def Cost (f : ℕ → G) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∃ L : List (G × G),
    handles L = f n ∧ (L.length:ℝ) ≤ a * (2 * (n:ℝ) + 1) + C

variable {f g : ℕ → G} {a b : ℝ}

theorem Cost.one : Cost (1 : ℕ → G) 0 := by
  exact ⟨0, fun n => ⟨[], rfl, by simp⟩⟩

theorem Cost.mul (hf : Cost f a) (hg : Cost g b) : Cost (f*g) (a+b) := by
  obtain ⟨C, hc⟩ := hf
  obtain ⟨D, hd⟩ := hg
  refine ⟨C + D, fun n => ?_⟩
  obtain ⟨L, hl, hL⟩ := hc n
  obtain ⟨K, hk, hK⟩ := hd n
  refine ⟨L ++ K, ?_, ?_⟩
  · rw [Pi.mul_apply, ← hl, ← hk]
    simp [handles]
  · rw [List.length_append, Nat.cast_add]
    linarith

theorem Cost.inv (hf : Cost f a) : Cost f⁻¹ a := by
  have hinv (L : List (G × G)) :
      handles (L.reverse.map Prod.swap) = (handles L)⁻¹ := by
    induction L with
    | nil => simp [handles]
    | cons p L ih =>
      rw [List.reverse_cons, List.map_append]
      have happ (M : List (G × G)) (p : G × G) :
          handles (M ++ [p]) = handles M * (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) := by
        simp [handles]
      rw [List.map_singleton, happ, ih]
      change (handles L)⁻¹ * (p.2*p.1*p.2⁻¹*p.1⁻¹) =
        (p.1*p.2*p.1⁻¹*p.2⁻¹ * handles L)⁻¹
      simp [mul_assoc]
  obtain ⟨C, hc⟩ := hf
  refine ⟨C, fun n => ?_⟩
  obtain ⟨L, hL, h⟩ := hc n
  refine ⟨L.reverse.map Prod.swap, by rw [hinv, hL, Pi.inv_apply], by simpa using h⟩

theorem Cost.nonneg (hf : Cost f a) : 0 ≤ a := by
  obtain ⟨C, hc⟩ := hf
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (-a))
  have ht := (div_lt_iff₀ (by linarith : 0 < -a)).mp hn
  obtain ⟨L, _, hL⟩ := hc n
  nlinarith [Nat.cast_nonneg (α := ℝ) L.length, Nat.cast_nonneg (α := ℝ) n]

theorem Cost.ker (h : f ∈ commutator (ℕ → G)) : Cost f 0 := by
  rw [commutator_eq_closure] at h
  induction h using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨x,y,rfl⟩ := mem_commutatorSet_iff.mp hu
    exact ⟨1, fun n => ⟨[(x n, y n)], by simp [handles, commutatorElement_def], by simp⟩⟩
  | one => exact Cost.one
  | mul x y _ _ hx hy => simpa only [zero_add] using hx.mul hy
  | inv x _ hx => exact hx.inv

abbrev SeqAb (G : Type) [Group G] := Additive (Abelianization (ℕ → G))

def π (f : ℕ → G) : SeqAb G := Additive.ofMul (Abelianization.of f)

@[simp] theorem pi_mul (f g : ℕ → G) : π (f*g) = π f + π g := by
  simp [π]

@[simp] theorem pi_inv (f : ℕ → G) : π f⁻¹ = -(π f) := by
  simp [π]

@[simp] theorem pi_zpow (f : ℕ → G) (t : ℤ) : π (f^t) = t • π f := by
  simp [π]

theorem Cost.congr (h : π f = π g) (hf : Cost f a) : Cost g a := by
  have ha : Abelianization.of f = Abelianization.of g := Additive.ofMul.injective h
  have hk : f⁻¹*g ∈ commutator (ℕ → G) := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel]
  simpa using hf.mul (Cost.ker hk)

def odd (x : G) : ℕ → G := fun n => x ^ (2*n+1)

theorem odd_zpow (x : G) (t : ℤ) : odd (x^t) = (odd x)^t := by
  funext n
  change (x^t)^(2*n+1) = (x^(2*n+1))^t
  rw [← zpow_natCast, ← zpow_natCast x, ← zpow_mul, ← zpow_mul, mul_comm t]

theorem Cost.pants (x y : G) :
    Cost (odd (x*y) * (odd y)⁻¹ * (odd x)⁻¹) (1/2) := by
  refine ⟨0, fun n => ?_⟩
  obtain ⟨L, hL, hlen⟩ := K2148.pants_exact x y n
  refine ⟨L, ?_, ?_⟩
  · simpa only [Pi.mul_apply, Pi.inv_apply, odd] using hL
  · rw [hlen]
    linarith

end
end K2148.Stable
