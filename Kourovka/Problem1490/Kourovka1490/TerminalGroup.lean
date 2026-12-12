import Kourovka1490.TerminalLift
import Kourovka1490.Direction
import Kourovka1490.DirectionSpacing

/-! # The second double is impossible when the first has degree p -/

namespace Kourovka1490.Terminal
set_option maxHeartbeats 1200000

open Kourovka1489 Kourovka1489.Graded Diamond

universe u
variable {G : Type u} [Group G] {p r m a K : ℕ}

section Directions

variable [Fact p.Prime] {X Y : ModLie G p}

def Coordinates (π : Kourovka1490.Power.Plane («prefix» G r) p) (X Y : ModLie G p) : Prop :=
  ∀ g : G, (first p g).val =
    π.u (QuotientGroup.mk' (gamma G r) g) • X +
    π.v (QuotientGroup.mk' (gamma G r) g) • Y

lemma plane (R : Run (W G p) X Y p r) :
    ∃ ρ : Kourovka1490.Power.Plane («prefix» G r) p, Coordinates ρ X Y := by
  have hp := R.hp
  have hr := R.hr
  have hne : ⁅Y,X⁆ ≠ 0 := R.start.ne 1 le_rfl (by omega)
  obtain ⟨π,hπ⟩ := coords_exist R.q hne
  let Q := QuotientGroup.mk' (gamma G r)
  choose s hs using (QuotientGroup.mk'_surjective (gamma G r))
  have same (g h : G) (e : Q g = Q h) : π.u g = π.u h ∧ π.v g = π.v h := by
    apply coords_unique hne
    rw [← hπ, ← hπ]
    have hg : g ∈ gamma G 0 := Subgroup.mem_top g
    have hh : h ∈ gamma G 0 := Subgroup.mem_top h
    have hmem : g⁻¹ * h ∈ gamma G r := QuotientGroup.eq.mp e
    exact congrArg (reduce G p) ((symb_eq_iff hg hh).mpr
      (Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (by omega) hmem))
  have prod (a b : «prefix» G r) :
      π.u (s (a*b)) = π.u (s a) + π.u (s b) ∧
      π.v (s (a*b)) = π.v (s a) + π.v (s b) := by
    rw [← π.umul, ← π.vmul]
    apply same
    rw [map_mul]
    exact (hs _).trans (congrArg₂ (· * ·) (hs a).symm (hs b).symm)
  have onto (x y : ZMod p) : ∃ a : «prefix» G r, π.u (s a) = x ∧ π.v (s a) = y := by
    obtain ⟨g,rfl,rfl⟩ := π.onto x y
    exact ⟨Q g,same _ _ (hs (Q g))⟩
  let ρ : Kourovka1490.Power.Plane («prefix» G r) p :=
    ⟨fun a => π.u (s a),fun a => π.v (s a),fun a b => (prod a b).1,
      fun a b => (prod a b).2,onto⟩
  refine ⟨ρ,?_⟩
  intro g
  change _ = π.u (s (Q g)) • X + π.v (s (Q g)) • Y
  obtain ⟨hu,hv⟩ := same (s (Q g)) g (hs _)
  rw [hu,hv,hπ]

lemma lift_one {π : Kourovka1490.Power.Plane («prefix» G r) p}
    {N : Subgroup («prefix» G r)} (hπ : Coordinates π X Y) (hc : N ≤ Subgroup.center _)
    {B : Finset (ZMod p)} {t : ZMod p} (h : Direction.Admissible π N B t) :
    ∃ x : G, (QuotientGroup.mk' (gamma G r) x)^p ∈ Subgroup.center («prefix» G r) ∧
      (first p x).val = X+t • Y := by
  obtain ⟨_,g,hg,hu,hv⟩ := h
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (gamma G r) g
  exact ⟨x,hc hg,by rw [hπ x,hu,hv,one_smul]⟩

variable [Finite G]

theorem eliminate (hg : IsPGroup p G) (R : Run (W G p) X Y p r)
    (h1 : Elementary G p 1) (ht : r < 3*(r-p))
    (hk : Nat.card (ConjClasses («prefix» G r)) ≤ K*p^3) (hK : K+6 < p)
    (hrd : width G p (r-1) = 2) : False := by
  let : Group.IsNilpotent G := hg.isNilpotent
  have hp : p.Prime := Fact.out
  have hr := R.hr
  have hq := hg.to_quotient (gamma G r)
  obtain ⟨hc,hsize⟩ := Direction.final_double G hp hg (by omega : 0 < r) hrd
  have hgen := Direction.generates hp hq hk (by omega) _ hc hsize.ge
  have hg' : Subgroup.closure {g : «prefix» G r | g^p ∈ Subgroup.center («prefix» G r)} = ⊤ := by
    apply top_unique
    apply hgen.ge.trans
    apply Subgroup.closure_mono
    intro g hn
    exact hc hn
  obtain ⟨π,hπ⟩ := plane R
  let i := r-p-1
  obtain ⟨B,hB,hno⟩ := R.obstruction (by omega : i+1+p = r)
  obtain ⟨t,u,v,htu,htv,huv,ht',hu,hv⟩ := Direction.three hq hk hK _ hc hsize.ge π B hB
  obtain ⟨x,hx,ex⟩ := lift_one hπ hc ht'
  obtain ⟨y,hy,ey⟩ := lift_one hπ hc hu
  obtain ⟨z,hz,ez⟩ := lift_one hπ hc hv
  apply hno t u v htu htv huv ht'.1 hu.1 hv.1
  exact from_group hg (by omega) (by omega : i+p+1 = r) (by omega) h1 hg' hx hy hz ex ey ez

end Directions

/-- With the same prime cutoffs as the tracked-position estimates, the
first double of degree p cannot be followed by another wide layer. -/
theorem no_second (G : Type u) [Group G] [Finite G] (hp : p.Prime) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hlarge : 2*3+6*a+4+4*kernelBudget 3 < p) (hpoly : 25*(6*a+8)^2 < p)
    (hr : p < r) (hc : r ≤ Group.nilpotencyClass G) (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < p-1 → width G p i = 1)
    (hd : 2 ≤ width G p (p-1))
    (ht : ∀ i, p ≤ i → i < r-1 → width G p i = 1)
    (hrd : 2 ≤ width G p (r-1)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hgp := IsPGroup.of_card hg
  let : Group.IsNilpotent G := hgp.isNilpotent
  have hp' := Count.large_prime hpoly
  have hd' := (Count.first_position G hp hg hk hlarge hpoly (j := p)
    (by omega) (by omega) hs hd).2
  obtain ⟨hgap,hthree,hw,hcount,hK⟩ := Direction.short_data G hp hg hk hlarge hpoly hr hc
    hfirst hs hd' ht hrd
  have hdet : Detect G (p-1) := by
    by_contra h
    have hdg := radical_diagonal hp hgp (j := p) (by omega) (by omega) hfirst hs hd' h
    have := Count.first_bound G hp (by omega) hg hk (j := p) (by omega) hfirst hs hd'
      (ht p le_rfl (by omega)) hdg
    omega
  have h1 := elementary_of_line hp hgp (hs 1 le_rfl (by omega))
  have hn : p-1 = p-2+1 := by omega
  rw [hn] at hs hd'
  have P := group_pattern hgp (by omega : 5 ≤ p-2) hfirst hs hd'
  obtain ⟨X,Y,hA⟩ := P.exists_adapted (by omega : p-2+2 < 2*p)
  have R : Run (W G p) X Y p r := by
    refine ⟨hA,by omega,hgap,?_,?_,?_⟩
    · have h := (detect_iff (h1.mono (by omega : 1 ≤ p-1))).mp hdet
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    · rintro (_|i) hi hi'
      · omega
      rw [finrank_eq_width hgp (h1.mono (by omega : 1 ≤ i)),ht i (by omega) (by omega)]
    · have h := finrank_eq_width hgp (h1.mono (by omega : 1 ≤ r-1))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r),hw] at h
      exact h.ge
  exact eliminate hgp R h1 hthree hcount hK hw

#print axioms no_second
end Kourovka1490.Terminal
