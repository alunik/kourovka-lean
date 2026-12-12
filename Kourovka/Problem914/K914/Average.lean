import K914.AverageKernel
import K914.AverageMove
import K914.Joint
import K914.Chart

/-! # Averaging over the finite matched covers

The finite coprime action controls the square of the primary ring.
For its second square, compare a swap before and after averaging.
The initial left coordinate and the final one then have identical
displacements on every complementary coordinate. Their quotient is
the matched lift of a commutator, so the full joint kernel kills it.
-/

set_option autoImplicit false

namespace K914
open PairOps
open scoped commutatorElement

universe u
variable {G : Type u} [Group G] {ι : Type} {π : Set ℕ} {F : ι → Subgroup G}
variable {i j k : ι} {p : ℕ}
namespace Average

variable (h : Reduced π F)
variable (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))
variable (hP : LocalPi {p} (⨆ i, parts (F i) {p} (h.ab i)))
variable (hQ : LocalPi {p}ᶜ (⨆ i, parts (F i) {p}ᶜ (h.ab i)))

include h in
theorem chart_of_ne (hij : i ≠ j) :
    ∃ (R : Type u) (_ : NonUnitalCommRing R), Nonempty (PairChart (F i) (F j) R) :=
  pair_chart (h.ab i) (h.ab j) (h.swap i j).fact (h.core hij) (h.core hij.symm)

include h laws hQ in
private theorem triple_of_ne (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Triple p (F i) (F j) (F k) :=
  ⟨hQ.mono (h.jointProd_le laws _ hij hik hjk),
    h.jointProd_normalizer laws _ hij hik hjk,
    h.jointProd_factor laws _ hij hik hjk⟩

variable [Fact p.Prime]
variable {R : Type*} [NonUnitalCommRing R] (C : PairChart (F i) (F j) R)
variable {X Y : Subgroup G}

include h laws hP hQ C in
private theorem lift_in_other_kernel (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : R) (hx : x ∈ square (pRing R p)) (y : R) (hy : y ∈ square (pRing R p)) :
    PairKer {p} (F i) (F k) (C.a (-(x*y)) : G) := by
  obtain ⟨X,Y,hl,hr,fx,fy,hs,hx',hy',ux,vy⟩ := cover h C (square_le _) hx hy
  have hPX : IsPGroup p X := pgroup_of_local
    (local_p h hP hl (fun g hg => (ux g hg).1.2.1))
  have hd : Disjoint X Y := (h.disjoint i).mono hl (hr.trans (le_rest hij.symm))
  have T := triple_of_ne h laws hQ hij hik hjk
  have hcent : ∀ g ∈ X, ∀ w ∈ jointKer {p}ᶜ (F k) (F i) (F j), Commute g w := by
    intro g hg w hw
    obtain ⟨z,hz,rfl⟩ := (ux g hg).2
    exact square_commutes h laws hP C hij hik hjk T hw hz
  obtain ⟨S, instS, ⟨D⟩⟩ := chart_of_ne h hik.symm
  let a := (C.a x)⁻¹
  let b := C.b y
  have ha : (a : G) ∈ X := X.inv_mem hx'
  obtain ⟨z,hz,t,ht,he⟩ := hs b hy' a ha
  have hswap := C.swap_comm_lift (u := a) (v := b)
    (u' := ⟨z, hl hz⟩) (v' := ⟨t, hr ht⟩) he
  rw [show a⁻¹ = C.a x from inv_inv _, C.comm_lift_lift] at hswap
  rw [hswap, Subgroup.coe_mul, ← show (a : G)⁻¹ = (C.a x : G) from inv_inv _]
  refine ker_of_disp_equal h laws {p} hik.symm a.property (hl hz)
    (ux _ (X.mul_mem (X.inv_mem ha) hz)).1.2.1 ?_
  intro c hc
  have ratio := disp_ratio_ker h laws {p}ᶜ hik.symm hjk.symm hc a.property b.property
    (hl hz) (hr ht) he
  have heq := moved_equal h laws D hl hik.symm hjk.symm hPX hcent ⟨a,ha⟩ ⟨z,hz⟩
    ⟨c,hc⟩ ⟨_,h.act_mem k t c⟩ ratio
  exact heq.trans (common_disp h laws D hl hik.symm hjk.symm hPX hcent hr hs hd t ht
    ⟨c,hc⟩ ⟨z,hz⟩).symm


include h laws hP hQ C in
theorem primary_ring_zero (hpπ : p ∈ π) (hij : i ≠ j) (z : R) (hz : AddPi {p} z) :
    z = 0 := by
  refine C.square_vanish p (chart_torsion h C) ?_ z hz
  intro x hx y hy
  have ht : ∀ g ∈ F i, IsOfFinOrder g := fun g hg => (h.torsion _ g hg).1
  have hpz : PiElem {p} (C.a (-(x*y)) : G) :=
    (C.pi_left_iff ht _).mpr ((pRing R p).neg_mem ((pRing R p).mul_mem
      (square_le _ hx) (square_le _ hy)))
  have hv : (C.a (-(x*y)) : G) = 1 := by
    apply h.fullKer_eq_one laws {p} (hP.mono_primes (Set.singleton_subset_iff.mpr hpπ))
      (C.a _).property hpz
    intro k hik
    by_cases hk : j = k
    · subst k
      exact C.lift_ker ht hpz
    · exact lift_in_other_kernel h laws hP hQ C hij hik hk x hx y hy
  have ha : C.a (-(x*y)) = 1 := Subtype.ext hv
  have h0 : C.a 0 = 1 := by
    apply C.left_inj
    rw [map_one]
    apply AddMonoid.End.ext
    intro v
    rw [C.left_lift, zero_mul, add_zero, AddMonoid.End.one_apply]
  exact neg_eq_zero.mp (C.pi_a_injective (ha.trans h0.symm))

end Average

/-- Every primary element of a pair commutator subgroup is trivial once
both complementary primary subproducts are locally finite over their blocks. -/
theorem Reduced.derived_p_eq_one (h : Reduced π F)
    (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))
    (p : ℕ) [Fact p.Prime] (hpπ : p ∈ π)
    (hP : LocalPi {p} (⨆ i, parts (F i) {p} (h.ab i)))
    (hQ : LocalPi {p}ᶜ (⨆ i, parts (F i) {p}ᶜ (h.ab i)))
    {i j : ι} (hij : i ≠ j) (x : G) (hx : x ∈ ⁅F i ⊔ F j, F i ⊔ F j⁆)
    (hp : PiElem {p} x) : x = 1 := by
  obtain ⟨R, instR, ⟨C⟩⟩ := Average.chart_of_ne h hij
  rw [← C.emb_range] at hx
  obtain ⟨z,rfl⟩ := hx
  have hz := PiElem.of_map C.emb C.emb_inj hp
  have he := Average.primary_ring_zero h laws hP hQ C hpπ hij z.toAdd hz
  have h1 : z = 1 := congrArg Multiplicative.ofAdd he
  rw [h1, map_one]

end K914
