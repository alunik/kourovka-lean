import Kohl.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

namespace Kohl
open Tag

/-- The polynomial bound here is just a convenient way to avoid real logarithms. -/
private theorem fourth (k : ℕ) (h : 4 ≤ k) : k^4 ≤ 5^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ 5]
    have he : (k+1)^4 ≤ 5*k^4 := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
      rw [ha]
      have ee : 5 * (4+a)^4 = (4+a+1)^4 + (4*a^4+60*a^3+330*a^2+780*a+655) := by ring
      rw [ee]
      omega
    exact he.trans (by omega)

private theorem exponent_bound {b n k : ℕ} (hb : 1 ≤ b) (hn : (b+2)^3*b ≤ n)
    (hk : 5^k ≤ (n+2)^3) : k < n/b + 1 := by
  let K := n/b + 1
  have hbig : (b+2)^3 < K := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hb).2 hn)
  have hsmall : 4 ≤ K := by
    have : 3^3 ≤ (b+2)^3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have htop : n + 2 ≤ K * (b+2) := by
    have h : n < K * b := by
      rw [← Nat.div_lt_iff_lt_mul hb]
      exact Nat.lt_succ_self _
    rw [Nat.mul_add]
    omega
  by_contra! hc
  have he : K^4 ≤ (n+2)^3 :=
    (fourth K hsmall).trans ((Nat.pow_le_pow_right (by decide : 0 < 5) hc).trans hk)
  have hh := he.trans (Nat.pow_le_pow_left htop 3)
  rw [mul_pow,show K^4 = K^3*K by ring] at hh
  have hlt := Nat.mul_lt_mul_of_pos_left hbig (show 0 < K^3 by positivity)
  exact (Nat.not_lt_of_ge hh) hlt

private abbrev Candidates (K : ℕ) := (Tag ⊕ Unit) ⊕ (Bool × Fin K)

private def dest {K : ℕ} : Candidates K → Node
  | .inl (.inl t) => (t,0)
  | .inl (.inr _) => (S,-1)
  | .inr (e,k) => (A e,(5:ℤ)^k.val)

theorem sparse (s : Set (Equiv.Perm ℤ)) (π : ℤ → Node)
    (hp : ∀ x : ℤ, (π x).2.natAbs ≤ x.natAbs + 1)
    (hr : ∀ x y : ℤ, Related s x y ↔ Conn (π x) (π y))
    (cover : ∀ p : Node, (∃ t : Tag, Conn p (t,0)) ∨ Conn p (S,-1) ∨
        ∃ (e : Bool) (k : ℕ), (5:ℕ)^k ≤ (p.2.natAbs + 1)^3 ∧ Conn p (A e,(5:ℤ)^k)) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ T : Finset ℤ,
      (∀ x ∈ T, x.natAbs ≤ n) →
      (∀ x ∈ T, ∀ y ∈ T, Related s x y → x = y) →
      m * T.card ≤ n := by
  intro m
  let b := 4*(m+1)
  have hb : 1 ≤ b := by dsimp [b]; omega
  refine ⟨(b+2)^3*b + 2*m*(Fintype.card Tag+3), ?_⟩
  intro n hn T hw ht
  let K := n/b+1
  have reaches (x : ↥T) : ∃ i : Candidates K, Conn (π x) (dest i) := by
    rcases cover (π x) with ⟨t,h⟩ | h | ⟨e,k,hk,h⟩
    · exact ⟨.inl (.inl t),h⟩
    · exact ⟨.inl (.inr ()),h⟩
    · have hs : (π x).2.natAbs+1 ≤ n+2 := by
        have := hp x
        have := hw x x.property
        omega
      have hl : k < K := exponent_bound hb (by omega : (b+2)^3*b ≤ n)
        (hk.trans (Nat.pow_le_pow_left hs 3))
      exact ⟨.inr (e,⟨k,hl⟩),h⟩
  choose f hf using reaches
  have hfi : Function.Injective f := by
    intro x y he
    have h := hf x
    rw [he] at h
    apply Subtype.ext
    exact ht x x.property y y.property ((hr x y).mpr (.trans _ _ _ h (.symm _ _ (hf y))))
  have hcard := Fintype.card_le_of_injective f hfi
  simp only [Candidates, Fintype.card_coe, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  have hbound := Nat.mul_le_mul_left m hcard
  have hmul := Nat.mul_div_le n b
  have ha : 4*m*(n/b) ≤ n := le_trans (Nat.mul_le_mul_right _ (by dsimp [b]; omega : 4*m ≤ b)) hmul
  have hc : 2*m*(Fintype.card Tag+3) ≤ n := by omega
  dsimp [K] at hbound
  nlinarith only [hbound,ha,hc]

end Kohl
