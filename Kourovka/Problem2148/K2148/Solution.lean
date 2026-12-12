import K2148.Directions
import K2148.Axis
import K2148.AxisIndex
import K2148.PowerSeed

/-!
# A negative answer to Kourovka Notebook 21.48

Use proper thin Cayley metrics as the invariant on the projected quotients.
Starting from the free group, choose an oriented direction in each surviving
free pair. A central power in its commensurator supplies the markings and
the filling theorem, with the depth chosen before the central twist.
-/

namespace K2148

theorem deep_power {P : Subgroup Ground} [P.Normal] {x : Ground}
    (hp : Hyper (Ground ⧸ P)) (ho : Orientation (QuotientGroup.mk' P x)) :
    ∃ m : ℕ, 0 < m ∧ Deep Good P (x ^ m) := by
  obtain ⟨X,D,hX,ht⟩ := hp
  let a := QuotientGroup.mk' P x
  obtain ⟨⟨R,hc⟩,hm,hf⟩ := X.axis hX ht a ho.infinite
  obtain ⟨m,hpos,hh,hd,hi⟩ := oriented_power ho.infinite ho hf
  refine ⟨m,hpos,?_⟩
  have hd' : Direction (CommAxis a) (QuotientGroup.mk' P (x^m)) := by
    rw [map_pow]
    exact hd
  apply Cay.deep_of_direction hX ht hc hm _ hd'
  · simpa only [map_pow] using hi
  · intro j hj
    rw [map_pow,← zpow_natCast,← zpow_mul] at hj
    exact (mul_eq_zero.mp (ho.infinite _ hj)).resolve_left (Int.natCast_ne_zero_iff_pos.mpr hpos)

theorem good_supply (P : Subgroup Ground) [P.Normal] (h : Good P)
    (f : Ground →* Ground) (hi : Function.Injective ((QuotientGroup.mk' P).comp f)) :
    ∃ w, w ≠ 1 ∧ Deep Good P (f w) := by
  obtain ⟨_,X,D,hX,ht⟩ := h
  let F := (QuotientGroup.mk' P).comp f
  have ha (j : ℤ) (hj : (F (FreeGroup.of true)) ^ j = 1) : j = 0 :=
    letter_infinite true j (hi (by rw [map_zpow,map_one]; exact hj))
  obtain ⟨⟨R,hc⟩,hm,_⟩ := X.axis hX ht _ ha
  obtain ⟨w,ho⟩ := Cay.pair_direction hX ht F hi hc hm
  obtain ⟨m,hpos,hdeep⟩ := deep_power (P := P) (x := f w) ⟨X,D,hX,ht⟩ ho
  refine ⟨w^m,?_,by rwa [map_pow]⟩
  intro he
  have he' : (F w) ^ (m:ℤ) = 1 := by rw [zpow_natCast,← map_pow,he,map_one]
  exact (Int.natCast_ne_zero_iff_pos.mpr hpos) (ho.infinite _ he')

/-- A group with no free subgroup of rank two and an unbounded, nonadditive
homogeneous quasimorphism to the reals. -/
theorem kourovka_21_48 : Counterexample := by
  obtain ⟨X,hX,ht⟩ := freeCay
  obtain ⟨m,hm,hdeep⟩ := deep_power (P := ⊥) ⟨X,0,hX,ht⟩ seed_direction.2
  exact of_power_bases hm hdeep good_supply

end K2148

#check @K2148.kourovka_21_48
#print axioms K2148.kourovka_21_48
