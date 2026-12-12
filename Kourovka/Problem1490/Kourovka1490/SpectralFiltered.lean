import Mathlib
import Kourovka1490.SpectralField
import Kourovka1490.SpectralLeading

/-!
# Two leading shifts force arbitrarily deep commutators on the tail

The first excess order which fails on every tail has a predecessor. At
that predecessor the coefficient array on a suitable tail must stay
nonzero after any further truncation. This contradicts the spectral lemma.
-/

namespace Kourovka1490.Spectral.FilteredBasis

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {F : FilteredBasis K L} {k D : ℕ} {a b : K} {f g : L →ₗ[K] L}

def Deep (F : FilteredBasis K L) (n D : ℕ) : Prop :=
  ∀ i j, n ≤ i → n ≤ j → ∀ x y : L, x ∈ F.level i → y ∈ F.level j →
    ⁅x,y⁆ ∈ F.level (i+j+D)

def Sharp (F : FilteredBasis K L) (D : ℕ) : Prop :=
  ∀ n, ¬ F.Deep n (D+1)

def tail (F : FilteredBasis K L) (t : ℕ) : FilteredBasis K L where
  level i := F.level (i+t)
  e i := F.e (i+t)
  anti := fun _ _ h => F.anti (Nat.add_le_add_right h t)
  mem i := F.mem (i+t)
  out i := by
    rw [show i+1+t = i+t+1 by omega]
    exact F.out _
  split i x hx := by
    rw [show i+1+t = i+t+1 by omega]
    exact F.split _ _ hx

theorem Shift.tail (hf : F.Shift k f a) (t : ℕ) : (F.tail t).Shift k f a := by
  refine ⟨hf.nonzero, hf.deriv, ?_, ?_⟩
  · intro i x hx
    change f x ∈ F.level (i+k+t)
    rw [show i+k+t = i+t+k by omega]
    exact hf.order _ _ hx
  · intro i
    change f (F.e (i+t)) - a • F.e (i+k+t) ∈ F.level (i+k+1+t)
    rw [show i+k+1+t = i+t+k+1 by omega, show i+k+t = i+t+k by omega]
    exact hf.basis _

theorem Deep.tail_order {t : ℕ} (h : F.Deep t D) : (F.tail t).Order (D+t) := by
  intro i j x y hx hy
  change ⁅x,y⁆ ∈ F.level (i+j+(D+t)+t)
  rw [show i+j+(D+t)+t = i+t+(j+t)+D by omega]
  exact h (i+t) (j+t) (by omega) (by omega) _ _ hx hy

theorem Sharp.tail (h : F.Sharp D) (t : ℕ) : (F.tail t).Sharp (D+t) := by
  intro n hh
  apply h (n+t)
  intro i j hi hj x y hx hy
  have hx' : x ∈ (F.tail t).level (i-t) := by
    change x ∈ F.level (i-t+t)
    rwa [Nat.sub_add_cancel (by omega : t ≤ i)]
  have hy' : y ∈ (F.tail t).level (j-t) := by
    change y ∈ F.level (j-t+t)
    rwa [Nat.sub_add_cancel (by omega : t ≤ j)]
  have he := hh (i-t) (j-t) (by omega) (by omega) x y hx' hy'
  change ⁅x,y⁆ ∈ F.level (i-t+(j-t)+(D+t+1)+t) at he
  rwa [show i-t+(j-t)+(D+t+1)+t = i+j+(D+1) by omega] at he

theorem Coeffs.persistent {c : ℕ → ℕ → K} (hc : F.Coeffs D c) (ho : F.Order D)
    (hs : F.Sharp D) (n : ℕ) : ∃ i j, c (i+n) (j+n) ≠ 0 := by
  by_contra! hzero
  apply hs n
  intro i j hi hj x y hx hy
  obtain ⟨u, hu⟩ := F.split i x hx
  obtain ⟨v, hv⟩ := F.split j y hy
  have hx' : F.Lead i x u := hu
  have hy' : F.Lead j y v := hv
  have he := hx'.bracket hy' ho (hc i j)
  have hz : c i j = 0 := by
    simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using hzero (i-n) (j-n)
  unfold Lead at he
  rw [hz, mul_zero, zero_smul, sub_zero] at he
  exact he

theorem exists_sharp {R : ℕ} (ho : F.Order 0) (hr : ∀ n, ¬ F.Deep n R) :
    ∃ t D, (F.tail t).Order D ∧ (F.tail t).Sharp D := by
  classical
  let P (d : ℕ) := ∀ n, ¬ F.Deep n d
  have hex : ∃ d, P d := ⟨R, hr⟩
  have hn : Nat.find hex ≠ 0 := by
    intro he
    have hm := Nat.find_spec hex
    rw [he] at hm
    exact hm 0 (fun i j _ _ => ho i j)
  let D := Nat.find hex - 1
  have hd : D+1 = Nat.find hex := by unfold D; omega
  have hs : F.Sharp D := by
    unfold Sharp
    rw [hd]
    exact Nat.find_spec hex
  have ha : ¬ P D := Nat.find_min hex (by omega)
  unfold P at ha
  push Not at ha
  obtain ⟨t, ht⟩ := ha
  exact ⟨t, D+t, ht.tail_order, hs.tail t⟩

/-- A bounded excess bracket order rules out two nonzero leading derivations,
one shifting by a single step, the other shifting by at least two. -/
theorem no_shifts [CharZero K] {R : ℕ} (hk : 2 ≤ k)
    (ho : F.Order 0) (hr : ∀ n, ¬ F.Deep n R)
    (hf : F.Shift 1 f a) (hg : F.Shift k g b) : False := by
  obtain ⟨t, D, hd, hs⟩ := exists_sharp ho hr
  obtain ⟨c, hc⟩ := hd.coeffs
  exact two_derivations hk (hc.recurrence hd (hf.tail t)) (hc.recurrence hd (hg.tail t))
    hc.alternating (hc.jacobi hd) (hc.persistent hd hs)

theorem arbitrarily_deep [CharZero K] (hk : 2 ≤ k) (ho : F.Order 0)
    (hf : F.Shift 1 f a) (hg : F.Shift k g b) (R : ℕ) :
    ∃ n, F.Deep n R := by
  by_contra h
  exact no_shifts hk ho (R := R) (fun n hn => h ⟨n, hn⟩) hf hg

end Kourovka1490.Spectral.FilteredBasis
