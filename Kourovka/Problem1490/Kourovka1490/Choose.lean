import Kourovka1490.Gap
import Kourovka1489.VariationLift
import Kourovka1489.VariationTransition

namespace Kourovka1490.Gap
open Kourovka1489 Finset
open scoped commutatorElement

universe u
variable {G : Type u} [Group G] {i j p b M : ℕ}

def leftBracket (x : G) (i : ℕ) : gamma G i →* layer G (i+1) where
  toFun y := ⟨QuotientGroup.mk' (gamma G (i+2)) ⁅x,(y:G)⁆,
    ⁅x,(y:G)⁆, LongPower.comm_mem_next x y.property, rfl⟩
  map_one' := by
    apply Subtype.ext
    change QuotientGroup.mk' (gamma G (i+2)) ⁅x,(1:G)⁆ = 1
    rw [commutatorElement_one_right,map_one]
  map_mul' a b := by
    apply Subtype.ext
    let f := QuotientGroup.mk' (gamma G (i+2))
    change f ⁅x, (a:G) * b⁆ = f ⁅x,(a:G)⁆ * f ⁅x,(b:G)⁆
    have hc : f ⁅x,(b:G)⁆ ∈ Subgroup.center («prefix» G (i+2)) :=
      layer_central G (i+1) ⟨_,LongPower.comm_mem_next x b.property,rfl⟩
    rw [commutatorElement_mul_right_eq_mul_conj, map_mul, map_mul, map_mul, map_inv,
      mul_assoc _ (f a) _, Subgroup.mem_center_iff.mp hc (f a), ← mul_assoc,
      mul_inv_cancel_right]

variable [Finite G]

theorem extra_kernel {B : Type*} [Group B] [Finite B]
    (hp : p.Prime) (hg : IsPGroup p G)
    (f : gamma G i →* B) (hc : Nat.card B < p ^ width G p i) :
    ∃ y : gamma G i, y.val ∉ gamma G (i+1) ∧ f y = 1 := by
  by_contra! h
  have hh : Nat.card f.ker ≤ Nat.card (gamma G (i+1)) := by
    let η : f.ker → gamma G (i+1) := fun y =>
      ⟨y.val.val,by by_contra hn; exact h y.val hn (MonoidHom.mem_ker.mp y.property)⟩
    exact Nat.card_le_card_of_injective η (fun x y e =>
      Subtype.ext (Subtype.ext (congrArg (fun v : gamma G (i+1) => (v : G)) e)))
  have hh' := f.ker.index_mul_card
  rw [Subgroup.index_ker, factor_card G hp hg i] at hh'
  have he := (Subgroup.card_le_card_group f.range).trans_lt hc
  have hn := Nat.mul_lt_mul_of_pos_right he (Nat.card_pos (α := gamma G (i+1)))
  exact (Nat.not_le.mpr hn) (hh'.symm.le.trans (Nat.mul_le_mul_left _ hh))

theorem choose_y (hp : p.Prime) (hg : IsPGroup p G) (x : G)
    (hwide : (if i = 0 then 3 else 2) ≤ width G p i)
    (hi : width G p (i+1) = 1)
    (hb : width G p b = 1) (hb' : width G p (b+1) = 1)
    (hbc : b < Group.nilpotencyClass G) :
    ∃ y ∈ gamma G i, y ∉ gamma G (i+1) ∧ ⁅y,x⁆ ∈ gamma G (i+2) ∧
      y ∈ Graded.transitionKernel G b := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  let F := leftBracket x i
  have flip (y : gamma G i) (hf : F y = 1) : ⁅(y:G),x⁆ ∈ gamma G (i+2) := by
    rw [← commutatorElement_inv]
    exact (gamma G (i+2)).inv_mem ((QuotientGroup.eq_one_iff _).mp
      (congrArg Subtype.val hf))
  by_cases h : i = 0
  · obtain ⟨u,hu,hnu⟩ : ∃ u ∈ gamma G b, u ∉ gamma G (b+1) := by
      by_contra! hn
      exact (gamma_lt G hbc).not_ge (fun g hg' => hn g hg')
    let D := (layerBracket G hu).comp (gamma G i).subtype
    have hc : Nat.card (layer G (i+1) × layer G (b+1)) < p^width G p i := by
      rw [Nat.card_prod, layer_card G hp hg, layer_card G hp hg, hi, hb',
        ← pow_add, Nat.pow_lt_pow_iff_right hp.one_lt]
      split at hwide <;> omega
    obtain ⟨y,hy,he⟩ := extra_kernel hp hg (F.prod D) hc
    have hd : ⁅u,(y:G)⁆ ∈ gamma G (b+2) := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' (gamma G (b+2)) ⁅u,(y:G)⁆ = 1
      rw [map_commutatorElement]
      exact congrArg Subtype.val (show D y = 1 from congrArg Prod.snd he)
    refine ⟨y,y.property,hy,flip y (congrArg Prod.fst he),?_⟩
    intro v hv
    rw [← commutatorElement_inv]
    exact (gamma G (b+2)).inv_mem (LongPower.transition_of_mem hp hg hb (y:G) hu hnu
      (by rw [← commutatorElement_inv]; exact (gamma G (b+2)).inv_mem hd) v hv)
  · have hc : Nat.card (layer G (i+1)) < p^width G p i := by
      rw [layer_card G hp hg, hi, Nat.pow_lt_pow_iff_right hp.one_lt]
      split at hwide <;> omega
    obtain ⟨y,hy,he⟩ := extra_kernel hp hg F hc
    refine ⟨y,y.property,hy,flip y he,?_⟩
    intro v hv
    exact Power.gamma_comm G b 1 (Subgroup.commutator_mem_commutator hv
      (Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (show 1 ≤ i by omega) y.property))

theorem choose_xz (hp : p.Prime) (hg : IsPGroup p G) (hi : i < b)
    (hwide : (if i = 0 then 3 else 2) ≤ width G p i)
    (hw : ∀ j, i < j → j < M → width G p j = 1)
    (hb : b+2 ≤ M) (hM : M ≤ Group.nilpotencyClass G) (hpM : M < p) :
    ∃ x z : G, z ∉ gamma G b ∧ ⁅z,x⁆ ∈ gamma G M ∧ z ∈ Graded.transitionKernel G b ∧
      ∀ j, j+1 < M → x ∉ Graded.transitionKernel G j := by
  let I := range (M-1)
  have hk : Pair.Small p (M-1) (⋃ i ∈ I, Graded.transitionKernel G i) :=
    Pair.kernels hp hg I
      (fun j hj => by have := mem_range.mp hj; omega)
      (card_image_le.trans (by simp [I]))
  obtain ⟨x,hx⟩ := hk.avoid (by omega)
  have hxx (j : ℕ) (hj : j+1 < M) : x ∉ Graded.transitionKernel G j :=
    fun hn => hx (Set.mem_biUnion (mem_range.mpr (by omega)) hn)
  obtain ⟨y,hy,hn,hh,hy'⟩ := choose_y hp hg x hwide (hw (i+1) (by omega) (by omega))
    (hw b hi (by omega)) (hw (b+1) (by omega) hb) (by omega)
  obtain ⟨u,hu,he⟩ := Variation.correct_lift (j:=M) (by omega) hh
    (fun s hs hs' => Variation.step_of_notMem hp hg (hw (s+1) (by omega) hs') (hxx s hs'))
  refine ⟨x,y*u,?_,he,?_,hxx⟩
  · intro hz
    have h' : y*u ∈ gamma G (i+1) :=
      Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) hi hz
    exact hn (by simpa only [mul_inv_cancel_right] using
      (gamma G (i+1)).mul_mem h' ((gamma G (i+1)).inv_mem hu))
  intro t ht
  have hu' : u ∈ gamma G 1 := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G)
    (show 1 ≤ i+1 by omega) hu
  have hut : ⁅t,u⁆ ∈ gamma G (b+2) :=
    Power.gamma_comm G b 1 (Subgroup.commutator_mem_commutator ht hu')
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅t,y⁆ y _, mul_assoc ⁅t,y⁆ _ _]
  exact (gamma G (b+2)).mul_mem (hy' t ht)
    (Subgroup.Normal.conj_mem _ hut _)

end Kourovka1490.Gap
