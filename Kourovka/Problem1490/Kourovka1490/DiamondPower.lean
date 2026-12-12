import Kourovka1490.DiamondGroup
import Kourovka1490.PowerDensity

/-! # A genuine quotient plane and the varying terminal bracket -/

namespace Kourovka1490.Diamond

open Kourovka1489 Kourovka1489.Graded

section Linear

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {W : ℕ → Submodule F L} {X Y : L} {n p : ℕ}

lemma coords_unique (hne : ⁅Y,X⁆ ≠ 0) {a b c d : F}
    (e : a • X + b • Y = c • X + d • Y) : a = c ∧ b = d := by
  have h1 := congrArg (fun z => ⁅Y,z⁆) e
  have h2 := congrArg (fun z => ⁅z,X⁆) e
  simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero] at h1
  simp only [add_lie, smul_lie, lie_self, smul_zero, zero_add] at h2
  constructor
  · apply sub_eq_zero.mp
    exact (smul_eq_zero.mp (show (a-c) • ⁅Y,X⁆ = 0 by rw [sub_smul,h1,sub_self])).resolve_right hne
  · apply sub_eq_zero.mp
    exact (smul_eq_zero.mp (show (b-d) • ⁅Y,X⁆ = 0 by rw [sub_smul,h2,sub_self])).resolve_right hne

lemma Adapted.slope [Module.Finite F L] [CharP F p] (a : Adapted W n X Y)
    (hp : p = n+2) (hd : Detects W (n+2)) :
    Function.Injective (fun s : F => E (X+s • Y) Y p) := by
  have hn := a.pattern.large
  have ht : (((n+1)/2:ℕ):F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact fun h => Nat.not_dvd_of_pos_of_lt (by omega) (show (n+1)/2+1 < p by omega)
      ((CharP.cast_eq_zero_iff F p _).mp h)
  have he := shear_last a.quiet (by omega) (middle F a.quiet a.b_ne).2
  intro s t h
  change E (X+s • Y) Y p = E (X+t • Y) Y p at h
  rw [hp, he s, he t] at h
  have e := add_left_cancel h
  have h' := (smul_eq_zero.mp ((sub_smul _ _ _).trans (sub_eq_zero.mpr e))).resolve_right
    (a.f_ne hd)
  exact mul_right_cancel₀ ht (sub_eq_zero.mp h')

end Linear

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

lemma coords_exist {X Y : ModLie G p} (q : Pair (W G p 1) X Y) (hne : ⁅Y,X⁆ ≠ 0) :
    ∃ π : Kourovka1490.Power.Plane G p, ∀ g : G,
      ((first p g : W G p 1) : ModLie G p) = π.u g • X + π.v g • Y := by
  choose u v huv using fun g : G => q.repr _ (first p g).property
  have h : ∀ g h : G, u (g*h) = u g + u h ∧ v (g*h) = v g + v h := by
    intro g h
    apply coords_unique hne
    have he : ((first p (g*h) : W G p 1) : ModLie G p) =
        (first p g : W G p 1).val + (first p h : W G p 1).val := by
      have hg : g ∈ gamma G 0 := Subgroup.mem_top g
      have hh : h ∈ gamma G 0 := Subgroup.mem_top h
      exact (congrArg (reduce G p) (symb_mul hg hh)).trans (map_add (reduce G p) _ _)
    rw [huv, he, ← huv g, ← huv h, add_smul, add_smul]
    abel
  have onto : ∀ x y, ∃ g : G, u g = x ∧ v g = y := by
    intro x y
    have hxy := (W G p 1).add_mem ((W G p 1).smul_mem x q.fst) ((W G p 1).smul_mem y q.snd)
    obtain ⟨g,hg,e⟩ := (mem_W_iff _).mp hxy
    exact ⟨g,coords_unique hne ((huv g).trans e)⟩
  exact ⟨⟨u,v,fun g h' => (h g h').1,fun g h' => (h g h').2,onto⟩,fun g => (huv g).symm⟩

theorem power_pair [Finite G] (hg : IsPGroup p G) (hp7 : 7 ≤ p)
    (hfirst : width G p 0 = 2) (hs : ∀ i, 1 ≤ i → i < p-1 → width G p i = 1)
    (hd : width G p (p-1) = 2) (hdet : Detect G (p-1)) :
    ∃ (π : Kourovka1490.Power.Plane G p) (X Y : ModLie G p),
      (∀ g : G, ((first p g : W G p 1) : ModLie G p) = π.u g • X + π.v g • Y) ∧
      Function.Injective (fun s : ZMod p => E (X+s • Y) Y p) := by
  let : Group.IsNilpotent G := hg.isNilpotent
  let n := p-2
  have h : p-1 = n+1 := by dsimp [n]; omega
  rw [h] at hs hd hdet
  have P := group_pattern hg (by omega : 5 ≤ n) hfirst hs hd
  obtain ⟨X,Y,a⟩ := P.exists_adapted (by omega : n+2 < 2*p)
  have h1 := elementary_of_line (Fact.out : p.Prime) hg (hs 1 le_rfl (by omega))
  have hD := (detect_iff (h1.mono (by omega : 1 ≤ n+1))).mp hdet
  obtain ⟨π,hπ⟩ := coords_exist a.pair (a.ne 1 le_rfl (by omega))
  exact ⟨π,X,Y,hπ,a.slope (p := p) (by omega) hD⟩

#print axioms radical_diagonal
#print axioms group_alternatives
#print axioms power_pair

end Kourovka1490.Diamond
