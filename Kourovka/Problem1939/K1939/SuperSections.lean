import K1939.SuperEigen

set_option autoImplicit false
open scoped commutatorElement
open Subgroup
namespace K1939.SuperAux
variable {G : Type} [Group G]

/-- Cauchy's theorem applied in the intersection of a nontrivial normal subgroup
of a finite p-group with its center. -/
private theorem central_prime [Finite G] {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G)
    (N : Subgroup G) [N.Normal] (hn : N ≠ ⊥) :
    ∃ u ∈ N, u ∈ center G ∧ u ^ p = (1 : G) ∧ u ≠ 1 := by
  have : Group.IsNilpotent G := hp.isNilpotent
  let C := N ⊓ center G
  have hc : C ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hn
  have hd : p ∣ Nat.card C := (hp.to_subgroup C).card_eq_or_dvd.resolve_left
    (C.one_lt_card_iff_ne_bot.mpr hc).ne'
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := C) p hd
  have h := orderOf_eq_prime_iff.mp ((orderOf_coe u).trans hu)
  exact ⟨u, u.property.1, u.property.2, h⟩

/-- The part killed by 5 of an abelian subgroup. -/
private def fifthPart (C : Subgroup G) (hc : ∀ u ∈ C, ∀ v ∈ C, Commute u v) :
    Subgroup G where
  carrier := {u | u ∈ C ∧ u ^ 5 = 1}
  one_mem' := ⟨C.one_mem, one_pow _⟩
  mul_mem' := by
    intro u v hu hv
    refine ⟨C.mul_mem hu.1 hv.1, ?_⟩
    rw [(hc u hu.1 v hv.1).mul_pow, hu.2, hv.2, one_mul]
  inv_mem' := by
    intro u hu
    refine ⟨C.inv_mem hu.1, ?_⟩
    rw [inv_pow, hu.2, inv_one]

/-- Extract a nontrivial elementary abelian section centralized by the 5-group. -/
theorem five_piece [Finite G] (P B : Subgroup G) [P.Normal] [B.Normal]
    (hp : IsPGroup 5 P) (hb : B ⊓ P ≠ ⊥) :
    ∃ V : Subgroup G, V.Normal ∧ V ≠ ⊥ ∧ V ≤ B ∧ V ≤ P ∧
      V ≤ centralizer (P : Set G) ∧ ∀ v ∈ V, v ^ 5 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : B.subgroupOf P ≠ ⊥ := by
    rw [ne_eq, subgroupOf_eq_bot, _root_.disjoint_iff]
    exact hb
  obtain ⟨u, hu, huz, hu5, hun⟩ := central_prime hp (B.subgroupOf P) hne
  let C := (B ⊓ P) ⊓ centralizer (P : Set G)
  have hc : ∀ u ∈ C, ∀ v ∈ C, Commute u v := fun u hu v hv =>
    mem_centralizer_iff.mp hv.2 u hu.1.2
  let V := fifthPart C hc
  have nv : V.Normal := by
    constructor
    intro v hv x
    refine ⟨(inferInstance : C.Normal).conj_mem v hv.1 x, ?_⟩
    change (MulAut.conj x v) ^ 5 = 1
    rw [← map_pow, hv.2, map_one]
  have huc : (u : G) ∈ C := by
    refine ⟨⟨hu, u.property⟩, mem_centralizer_iff.mpr ?_⟩
    intro g hg
    exact congrArg Subtype.val (mem_center_iff.mp huz ⟨g, hg⟩)
  have huv : (u : G) ∈ V := ⟨huc, congrArg Subtype.val hu5⟩
  have hv : V ≠ ⊥ := by
    intro hv
    rw [hv, mem_bot] at huv
    exact hun (Subtype.ext huv)
  exact ⟨V, nv, hv, fun _ h => h.1.1.1, fun _ h => h.1.1.2,
    fun _ h => h.1.2, fun _ h => h.2⟩

/-- If a normal subgroup is disjoint from the 5-group, projection to the
2-group quotient is faithful on it. A central involution lifts uniquely. -/
theorem two_piece [Finite G] (P B : Subgroup G) [P.Normal] [nb : B.Normal]
    (hq : IsPGroup 2 (G ⧸ P)) (hb : B ≠ ⊥) (hd : B ⊓ P = ⊥) :
    ∃ v ∈ B, v ∈ center G ∧ v ^ 2 = (1 : G) ∧ v ≠ 1 := by
  let f := QuotientGroup.mk' P
  have nB : (B.map f).Normal := nb.map f (QuotientGroup.mk'_surjective P)
  have hB : B.map f ≠ ⊥ := by
    intro h
    have hle : B ≤ P := by simpa only [f, QuotientGroup.ker_mk'] using (B.map_eq_bot_iff.mp h)
    exact hb ((inf_eq_left.mpr hle).symm.trans hd)
  obtain ⟨w, ⟨v, hv, rfl⟩, hwz, hw2, hwn⟩ := central_prime hq (B.map f) hB
  have h1 (a : G) (ha : a ∈ B) (hf : f a = 1) : a = 1 :=
    Subgroup.disjoint_def.mp (_root_.disjoint_iff.mpr hd) ha ((QuotientGroup.eq_one_iff _).mp hf)
  refine ⟨v, hv, mem_center_iff.mpr ?_, h1 _ (B.pow_mem hv _) ?_, ?_⟩
  · intro x
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply h1 ⁅x,v⁆ (B.mul_mem (nb.conj_mem v hv x) (B.inv_mem hv))
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp hwz _
  · rw [map_pow, hw2]
  · intro h
    exact hwn (h ▸ map_one f)

end K1939.SuperAux
