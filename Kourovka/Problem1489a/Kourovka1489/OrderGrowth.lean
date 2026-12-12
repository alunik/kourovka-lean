import Kourovka1489.OrderChain

/-! # Estimate the length and order of a power series -/
namespace Kourovka1489.JZ
open PCentral
variable {G : Type*} [Group G] [Finite G] {p t d m a : ℕ}
variable {S : ℕ → Subgroup G} [hN : ∀ i, (S i).Normal]

theorem strict_powers (hp : p.Prime) (hG : IsPGroup p G) (H : Subgroup G) (hne : H ≠ ⊥) :
    pPowers p H < H := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := (hG.to_subgroup H).exists_card_eq
  cases k with
  | zero =>
    rw [pow_zero] at hk
    exact (hne ((Subgroup.eq_bot_iff_card _).mpr hk)).elim
  | succ k =>
    obtain ⟨M, hn, hi, -⟩ := HallSubgroups.exists_normal_index hp hk
    have hle : pPowers p H ≤ M.map H.subtype := by
      rw [pPowers_le_iff]
      intro x hx
      refine ⟨(⟨x,hx⟩ : H)^p, ?_,rfl⟩
      rw [← hi]
      exact M.pow_index_mem _
    apply lt_of_le_not_ge (pPowers_le p H)
    intro hb
    have ht : M = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨y,hy,he⟩ := hle (hb x.property)
      rwa [← H.subtype_injective he]
    rw [ht,Subgroup.index_top] at hi
    exact hp.ne_one hi.symm

namespace PowerChain
variable (h : PowerChain p S)
include h

theorem vanishes (hp : p.Prime) (hG : IsPGroup p G) : ∃ n, S n = ⊥ := by
  by_contra! hne
  have bound (n : ℕ) : Nat.card (S n) + n ≤ Nat.card (S 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : S (n+1) < S n := by rw [h.step]; exact strict_powers hp hG _ (hne n)
      have := Subgroup.card_lt_of_lt hh
      omega
  have := bound (Nat.card (S 0)+1)
  omega

theorem layer_le (n : ℕ) : (S (n+1)).relIndex (S n) ≤ (S 1).relIndex (S 0) := by
  have hle : (S 1).subgroupOf (S 0) ≤ (h.iterMap n).ker := by
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [Nat.add_comm n 1]
    exact h.iter_mem (show x.val ∈ S 1 from hx) n
  have hr : (S n).map (QuotientGroup.mk' (S (n+1))) ≤ (h.iterMap n).range := by
    rintro _ ⟨y,hy,rfl⟩
    exact h.hits n hy
  have hc := Subgroup.card_le_of_le hr
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk', ← Subgroup.index_ker] at hc
  exact hc.trans (Subgroup.index_antitone hle)

theorem order_le (ht : (S 1).relIndex (S 0) ≤ p^t) (n : ℕ) :
    Nat.card (S 0) ≤ p^(n*t) * Nat.card (S n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := Subgroup.relIndex_mul_card (S (n+1)) (S n)
    rw [inf_eq_left.mpr (h.down n)] at hh
    calc
      _ ≤ p^(n*t)*Nat.card (S n) := ih
      _ = p^(n*t)*((S (n+1)).relIndex (S n)*Nat.card (S (n+1))) := by rw [hh]
      _ ≤ p^(n*t)*(p^t*Nat.card (S (n+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((h.layer_le n).trans ht))
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.succ_mul]

theorem last_order (hp : p.Prime) (hG : IsPGroup p G)
    (hi : Nat.card G ≤ Nat.card (S 0) * p^d) (q : ℕ)
    (hne : S q ≠ ⊥) (hb : S (q+1) = ⊥) :
    p^q ≤ Nat.card (ConjClasses G)*p^d := by
  have ht : (h.iterMap q).ker < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    apply hne
    apply bot_unique
    intro y hy
    obtain ⟨x,hx⟩ := h.hits q hy
    have hk : x ∈ (h.iterMap q).ker := he.symm ▸ Subgroup.mem_top x
    have hy' : y ∈ S (q+1) := (QuotientGroup.eq_one_iff _).mp
      (hx.symm.trans ((h.iterMap q).mem_ker.mp hk))
    rwa [hb] at hy'
  apply power_average hp hG _ hi _ ht
  intro x hx hpow
  apply hx
  rw [MonoidHom.mem_ker]
  change QuotientGroup.mk' _ ((x : G) ^ (p^q)) = 1
  rw [hpow, map_one]

theorem exponent_data (hp : p.Prime) (hm : Nat.card G = p^m)
    (hi : Nat.card G ≤ Nat.card (S 0)*p^d) (ht : (S 1).relIndex (S 0) ≤ p^t) :
    ∃ q : ℕ, m ≤ d + (q+1)*t ∧ p^q ≤ Nat.card (ConjClasses G) * p^d := by
  classical
  have hG := IsPGroup.of_card hm
  have hv := h.vanishes hp hG
  have ha := Nat.find_spec hv
  have ho := h.order_le ht (Nat.find hv)
  rw [ha, Subgroup.card_bot, mul_one] at ho
  have hbound : m ≤ d + Nat.find hv * t := by
    rw [← Nat.pow_le_pow_iff_right hp.one_lt, ← hm, pow_add, mul_comm]
    exact hi.trans (Nat.mul_le_mul_right _ ho)
  cases he : Nat.find hv with
  | zero =>
    rw [he, zero_mul] at hbound
    refine ⟨0,by omega,?_⟩
    rw [pow_zero]
    exact Nat.mul_pos Nat.card_pos (pow_pos hp.pos _)
  | succ q =>
    rw [he] at hbound ha
    have hne := Nat.find_min hv (show q < Nat.find hv by omega)
    exact ⟨q,hbound,h.last_order hp hG hi q hne ha⟩

end PowerChain
end Kourovka1489.JZ
