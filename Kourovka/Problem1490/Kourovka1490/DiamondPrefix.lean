import Kourovka1490.DiamondPower
import Kourovka1490.PowerFinal

/-!
# The density argument on the prefix of class p+1

The two coordinates factor through the prefix. The terminal bracket is still
evaluated in the original graded Lie algebra. The remaining hypothesis of
the final theorem is the compatible logarithm and collection data, needed
only under the contrary strict density inequality.
-/

namespace Kourovka1490.Diamond

open Kourovka1489 Kourovka1489.Graded

universe u
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]

def Compatible (π : Kourovka1490.Power.Plane («prefix» G (p+1)) p) (X Y : ModLie G p) : Prop :=
  ∀ g : G, ((first p g : W G p 1) : ModLie G p) =
    π.u (QuotientGroup.mk' (gamma G (p+1)) g) • X +
    π.v (QuotientGroup.mk' (gamma G (p+1)) g) • Y

lemma descend (π : Kourovka1490.Power.Plane G p) {X Y : ModLie G p}
    (hπ : ∀ g : G, ((first p g : W G p 1) : ModLie G p) = π.u g • X + π.v g • Y)
    (hne : ⁅Y,X⁆ ≠ 0) :
    ∃ ρ : Kourovka1490.Power.Plane («prefix» G (p+1)) p, Compatible ρ X Y := by
  let Q := QuotientGroup.mk' (gamma G (p+1))
  choose s hs using (QuotientGroup.mk'_surjective (gamma G (p+1)))
  have same (g h : G) (e : Q g = Q h) : π.u g = π.u h ∧ π.v g = π.v h := by
    apply coords_unique hne
    rw [← hπ, ← hπ]
    have hg : g ∈ gamma G 0 := Subgroup.mem_top g
    have hh : h ∈ gamma G 0 := Subgroup.mem_top h
    have hmem : g⁻¹ * h ∈ gamma G (p+1) := QuotientGroup.eq.mp e
    exact congrArg (reduce G p) ((symb_eq_iff hg hh).mpr
      (Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (by omega) hmem))
  have prod (a b : «prefix» G (p+1)) :
      π.u (s (a*b)) = π.u (s a) + π.u (s b) ∧
      π.v (s (a*b)) = π.v (s a) + π.v (s b) := by
    rw [← π.umul, ← π.vmul]
    apply same
    rw [map_mul]
    exact (hs _).trans (congrArg₂ (· * ·) (hs a).symm (hs b).symm)
  have onto (x y : ZMod p) : ∃ a : «prefix» G (p+1), π.u (s a) = x ∧ π.v (s a) = y := by
    obtain ⟨g,rfl,rfl⟩ := π.onto x y
    exact ⟨Q g,same _ _ (hs (Q g))⟩
  let ρ : Kourovka1490.Power.Plane («prefix» G (p+1)) p :=
    ⟨fun a => π.u (s a),fun a => π.v (s a),fun a b => (prod a b).1,
      fun a b => (prod a b).2,onto⟩
  refine ⟨ρ,?_⟩
  intro g
  change _ = π.u (s (Q g)) • X + π.v (s (Q g)) • Y
  obtain ⟨hu,hv⟩ := same (s (Q g)) g (hs _)
  rw [hu,hv,hπ]

lemma slope_bracket {L : Type*} [LieRing L] [LieAlgebra (ZMod p) L] {X Y : L}
    (hi : Function.Injective (fun s : ZMod p => E (X+s • Y) Y p)) : ⁅Y,X⁆ ≠ 0 := by
  intro he
  have hz (s : ZMod p) (n : ℕ) (hn : 0 < n) : E (X+s • Y) Y n = 0 := by
    induction n, hn using Nat.le_induction with
    | base =>
      change ⁅Y,X+s • Y⁆ = 0
      rw [lie_add,lie_smul,lie_self,smul_zero,add_zero,he]
    | succ k hk ih => rw [E_step,ih,zero_lie]
  have hp := (Fact.out : p.Prime).pos
  exact zero_ne_one (hi ((hz 0 p hp).trans (hz 1 p hp).symm))

theorem prefix_pair [Finite G] (hg : IsPGroup p G) (hp7 : 7 ≤ p)
    (hfirst : width G p 0 = 2) (hs : ∀ i, 1 ≤ i → i < p-1 → width G p i = 1)
    (hd : width G p (p-1) = 2) (hdet : Detect G (p-1)) :
    ∃ (π : Kourovka1490.Power.Plane («prefix» G (p+1)) p) (X Y : ModLie G p),
      Compatible π X Y ∧ Function.Injective (fun s : ZMod p => E (X+s • Y) Y p) := by
  obtain ⟨π,X,Y,hπ,hi⟩ := power_pair hg hp7 hfirst hs hd hdet
  obtain ⟨ρ,hρ⟩ := descend π hπ (slope_bracket hi)
  exact ⟨ρ,X,Y,hρ,hi⟩

/-- Group-level reduction of the prefix density bound to the logarithm. -/
theorem prefix_density [Finite G] (hg : IsPGroup p G) (hp7 : 7 ≤ p)
    (hfirst : width G p 0 = 2) (hs : ∀ i, 1 ≤ i → i < p-1 → width G p i = 1)
    (hd : width G p (p-1) = 2) (hdet : Detect G (p-1))
    (hlog : 2 * Nat.card («prefix» G (p+1)) <
          p * Nat.card {g : «prefix» G (p+1) // g^p = 1} →
      ∀ (π : Kourovka1490.Power.Plane («prefix» G (p+1)) p) (X Y : ModLie G p),
        Compatible π X Y → ∃ (A : Type u) (_ : AddCommGroup A),
          Nonempty (Kourovka1490.Power.LogData π A X Y)) :
    p * Nat.card {g : «prefix» G (p+1) // g^p = 1} ≤ 2 * Nat.card («prefix» G (p+1)) := by
  by_contra! h
  obtain ⟨π,X,Y,hπ,hi⟩ := prefix_pair hg hp7 hfirst hs hd hdet
  obtain ⟨A,inst,⟨B⟩⟩ := hlog h π X Y hπ
  exact (not_lt.mpr (B.density_bound hi)) h

#print axioms prefix_pair
#print axioms prefix_density

end Kourovka1490.Diamond
