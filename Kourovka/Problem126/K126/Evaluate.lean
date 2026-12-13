import K126.Weight
import K126.Slice
import K126.Partition

/-! Evaluation of the sum of the top matrix entries.
Sets moved by the seventh power contribute in sevens. Each fixed set is
an orbit of size seven, and its product is the seventh power of one sum. -/
set_option autoImplicit false
noncomputable section
open Finset Function
open scoped Classical
namespace K126

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {G : Type} [Group G] {π : F →* G} {s : G →* Multiplicative k}

private theorem cover {z : G} (hz : orderOf z = 7) (t y : G → k)
    (ht : (support t).Finite) (hy : (support y).Finite) :
    ∃ U : Finset G, support t ⊆ ↑U ∧ support y ⊆ ↑U ∧ tr z U = U := by
  let S := (ht.union hy).toFinset
  let U := S.biUnion (orb z)
  have sub : ↑S ⊆ (↑U : Set G) := fun x hx => mem_biUnion.mpr ⟨x,hx,mem_orb _ _⟩
  rw [show (↑S : Set G) = support t ∪ support y from Set.Finite.coe_toFinset _] at sub
  refine ⟨U,Set.Subset.trans Set.subset_union_left sub,
    Set.Subset.trans Set.subset_union_right sub, ?_⟩
  refine eq_of_subset_of_card_le ?_ (tr_card z U).ge
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,hm⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨b,hb,tr_of_mem (tr_orb hz b) hm⟩

private theorem fixed_value (d : Detector π) (r : Rigid π s) (w : F)
    (hw : concrete.σ w ≠ 1) (j : k) (O : Finset G) (hc : O.card = 7)
    (he : tr (π w ^ 7) O = O) :
    (∏ h ∈ O, d.d (w ^ 49) h) * weight π s O j =
    (∑ h ∈ O, if (s h).toAdd = j then d.d (w ^ 7) h else 0) * vec w j := by
  have hv : ∀ x ∈ O, d.d (w ^ 49) x = ∑ h ∈ O, d.d (w ^ 7) h := by
    intro x hx
    rw [d.cycle, orbit_norm (r.order hw) _ O hc he _ hx]
  rw [prod_congr rfl hv, prod_const, hc, ZMod.pow_card, weight, coeff_eq r hc hw he]
  split
  · next h =>
      obtain ⟨x,hx,ex⟩ := h
      apply congrArg (· * vec w j)
      refine sum_congr rfl ?_
      intro t ht
      have ej : (s t).toAdd = j := by
        rw [← orb_eq (r.order hw) he hc hx] at ht
        obtain ⟨i,_,rfl⟩ := mem_image.mp ht
        rw [map_mul, map_pow, r.zero, one_pow, one_mul, ex]
      rw [ite_eq_left ej]
  · next h =>
      rw [mul_zero, sum_eq_zero (fun x hx => ite_eq_right (fun he => h ⟨x,hx,he⟩)), zero_mul]

private theorem fixed_norm (d : Detector π) (r : Rigid π s) (w : F)
    (hw : concrete.σ w ≠ 1) (x : G) :
    d.d (w ^ 49) (π w ^ 7 * x) = d.d (w ^ 49) x := by
  have hz := r.order hw
  have hx := mem_orb (π w ^ 7) x
  have he := tr_orb hz x
  rw [d.cycle, d.cycle w x,
      orbit_norm hz _ _ (orb_card hz x) he _ (tr_of_mem he hx),
      orbit_norm hz _ _ (orb_card hz x) he _ hx]

theorem evaluate (d : Detector π) (r : Rigid π s) (w : F)
    (hw : concrete.σ w ≠ 1) (j : k) :
    (∑ᶠ O : Finset G, if O.card = 7 then
       (∏ h ∈ O, d.d (w ^ 49) h) * weight π s O j else 0) =
      (concrete.σ w).toAdd * vec w j := by
  let z := π w ^ 7
  have hz : orderOf z = 7 := r.order hw
  let t := fun h => if (s h).toAdd = j then d.d (w ^ 7) h else 0
  let y := d.d (w ^ 49)
  have ht : support t ⊆ support (d.d (w ^ 7)) := by
    intro x hx e
    exact hx (by simp [t,e])
  obtain ⟨U,hU,hy,stable⟩ := cover hz _ _ (d.finite (w ^ 7)) (d.finite (w ^ 49))
  let f := fun O : Finset G => if O.card = 7 then (∏ h ∈ O, y h) * weight π s O j else 0
  have hs : support f ⊆ ↑(U.powersetCard 7) := by
    intro O hO
    change f O ≠ 0 at hO
    by_cases hc : O.card = 7
    · refine mem_powersetCard.mpr ⟨?_,hc⟩
      intro x hx
      apply hy
      intro he
      exact hO (by rw [show f O = _ from ite_eq_left hc,
        prod_eq_zero hx (show y x = 0 from he), zero_mul])
    · exact (hO (ite_eq_right hc)).elim
  have per : ∀ O, (tr z)^[7] O = O := by
    intro O
    rw [tr_iter, (orderOf_eq_prime_iff.mp hz).1]
    simp [tr]
  have invariant : ∀ O, f (tr z O) = f O := by
    intro O
    unfold f
    rw [tr_card]
    split
    · next hc =>
      rw [weight_invariant r hw hc, tr, prod_image (fun _ _ _ _ e => mul_left_cancel e)]
      refine congrArg (· * weight π s O j) ?_
      exact prod_congr rfl (fun h _ => fixed_norm d r w hw h)
    · rfl
  have perm : ∀ O ∈ U.powersetCard 7, tr z O ∈ U.powersetCard 7 := by
    intro O hO
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp hO
    refine mem_powersetCard.mpr ⟨?_, (tr_card _ _).trans hc⟩
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact tr_of_mem stable (sub hg)
  change (∑ᶠ O, f O) = _
  rw [finsum_eq_sum_of_support_subset f hs, sum_cycles _ per f invariant _ perm,
    ← d.slice s r.shift w hw j, ← sum_orbits hz t ((d.finite _).subset ht) U (ht.trans hU) stable,
    sum_mul]
  refine Finset.sum_congr ?_ ?_
  · ext O; simp only [mem_filter]
  intro O hO
  obtain ⟨ho,he⟩ := mem_filter.mp hO
  have hc := (mem_powersetCard.mp ho).2
  unfold f
  rw [ite_eq_left hc]
  exact fixed_value d r w hw j O hc he

end K126
