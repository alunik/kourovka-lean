import K1829.Common
import K1829.SplitBasics

set_option autoImplicit false
namespace K1829.PrimeAux
open Subgroup

variable {F : GClass} {G : Type} [Group G]

theorem abelianImage (h : Rules F) (hg : F G)
    {H : Type} [CommGroup H] [Finite H] (f : G →* H) (hs : Function.Surjective f) : F H := by
  have := h.finite hg
  let i := MonoidHom.inl G H
  let j := MonoidHom.inr G H
  let a := (MonoidHom.id G).prod f
  have ii : Function.Injective i := fun _ _ e => congrArg Prod.fst e
  have ij : Function.Injective j := fun _ _ e => congrArg Prod.snd e
  have ia : Function.Injective a := fun _ _ e => congrArg Prod.fst e
  have ni : i.range.Normal := by
    constructor
    rintro _ ⟨x,rfl⟩ y
    exact ⟨y.1 * x * y.1⁻¹, Prod.ext rfl (by change 1 = y.2 * 1 * y.2⁻¹; simp)⟩
  have nj : j.range.Normal := by
    constructor
    rintro _ ⟨x,rfl⟩ y
    exact ⟨y.2 * x * y.2⁻¹, Prod.ext (by change 1 = y.1 * 1 * y.1⁻¹; simp) rfl⟩
  have na : a.range.Normal := by
    constructor
    rintro _ ⟨x,rfl⟩ y
    refine ⟨y.1 * x * y.1⁻¹, Prod.ext rfl ?_⟩
    change f (y.1 * x * y.1⁻¹) = y.2 * f x * y.2⁻¹
    rw [map_mul, map_mul, map_inv]
    simp [mul_assoc, mul_left_comm, mul_comm]
  have htop : a.range ⊔ i.range = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    rintro ⟨x,y⟩
    obtain ⟨z,rfl⟩ := hs y
    have ha : (z, f z) ∈ a.range := ⟨z,rfl⟩
    have hi : (z⁻¹ * x, (1 : H)) ∈ i.range := ⟨_,rfl⟩
    have hk : (z, f z) * (z⁻¹ * x,1) ∈ a.range ⊔ i.range :=
      mul_mem_sup ha hi
    simpa using hk
  exact h.of_injective_normal
    (h.join _ _ na ni (h.iso (MonoidHom.ofInjective ia) hg) (h.iso (MonoidHom.ofInjective ii) hg) htop)
    j ij nj

theorem seed {p : ℕ} (h : Rules F) (hpr : p.Prime) {L : Type} [Group L] [Finite L]
    (hL : F L) (hd : p ∣ Nat.card L) :
    ∃ (P : Type) (_ : Group P), F P ∧ Nat.card P = p := by
  have : Fact p.Prime := ⟨hpr⟩
  have hnt : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le hpr.one_lt (Nat.le_of_dvd Nat.card_pos hd))
  have := h.solv hL
  obtain ⟨M,hn,hidx⟩ := Split.prime_index (G := L)
  rw [← M.index_mul_card] at hd
  rcases hpr.dvd_mul.mp hd with hpq | hpm
  · have he : Nat.card (L ⧸ M) = p := by
      rw [← M.index_eq_card]
      exact ((Nat.prime_dvd_prime_iff_eq hpr hidx).mp hpq).symm
    have := isCyclic_of_prime_card he
    let : CommGroup (L ⧸ M) := IsCyclic.commGroup
    exact ⟨L ⧸ M, inferInstance, abelianImage h hL (QuotientGroup.mk' M)
      (QuotientGroup.mk'_surjective M), he⟩
  · have hlt : Nat.card M < Nat.card L := by
      conv_rhs => rw [← M.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos hidx.one_lt
    exact seed h hpr (h.normal hL M hn) hpm
termination_by Nat.card L
decreasing_by exact hlt

end K1829.PrimeAux
