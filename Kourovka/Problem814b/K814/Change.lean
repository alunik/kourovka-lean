import K814.Slope
import K814.Mix
import K814.Affine

namespace K814
open scoped Classical
variable {A G : Type} [Group A] [Group G] {u : A → ℕ} {w : G → ℕ} {n : ℕ}
  {r : A → A → Prop} {s : G → G → Prop}

/-- The change of coordinates defined on the integer grid has nonzero
diagonal, with each error term depending only on strictly higher slots. -/
theorem shift_pol (sr : ISeries r) (hu : Indexing r n u) (hw : Indexing s n w)
    (B : Chart u) (C : Chart w) (f : A →* G) (hf : ∀ x, w (f x) = u x) (i : ℕ) :
    ∃ a : ℚ, a ≠ 0 ∧ Pol (fun j z => coords i j (up z))
      (fun z => (shift B C f z i : ℚ) - a * (z i : ℚ)) := by
  let v := fun j z => coords i j (up z)
  have p (j : ℕ) (hj : i < j) : Pol v (fun z => (B.c (B.d z) j : ℚ)) := by
    by_cases h : Active u j
    · simp only [B.active _ h]; exact Pol.var (v := v) ⟨j,hj⟩
    · simp only [B.inactive _ h,Int.cast_zero]; exact Pol.const _
  have q (j : ℕ) (hj : i < j) : Pol v (fun z => (C.c (C.d (unused u z)) j : ℚ)) := by
    by_cases h : Active w j
    · simp only [C.active _ h]
      by_cases e : Active u j
      · simp only [unused,ite_eq_left e,Int.cast_zero]; exact Pol.const _
      · simp only [unused,ite_eq_right e]; exact Pol.var (v := v) ⟨j,hj⟩
    · simp only [C.inactive _ h,Int.cast_zero]; exact Pol.const _
  have fp (j : ℕ) (hj : i < j) : Pol v (fun z => (C.c (f (B.d z)) j : ℚ)) := by
    obtain ⟨b,_,_,hb⟩ := slope sr hu hw B C f hf j
    have h := strip sr hu hw B C f j b hb B.d (fun l hl => p l (hj.trans hl)) hf
    simpa only [sub_add_cancel] using h.add ((Pol.const b).mul (p j hj))
  obtain ⟨a,ne,absent,ha⟩ := slope sr hu hw B C f hf i
  refine ⟨a,ne,?_⟩
  have h := strip sr hu hw B C f i a ha B.d p hf
  have c := C.corr v (fun z => f (B.d z)) (fun z => C.d (unused u z)) i fp q
  convert c.add h using 1
  funext z
  simp only [shift,mix,Int.cast_add,Int.cast_sub]
  by_cases hu' : Active u i
  · have hw' : Active w i := by
      obtain ⟨hn,x,hx⟩ := hu'
      exact ⟨hn,f x,(hf x).trans hx⟩
    simp only [C.active _ hw',B.active _ hu',unused,ite_eq_left hu',Int.cast_zero]
    ring
  · simp only [absent hu',C.cd,B.cd,unused,ite_eq_right hu',Int.cast_zero]
    ring

theorem shift_aff (sr : ISeries r) (hu : Indexing r n u) (hw : Indexing s n w)
    (B : Chart u) (C : Chart w) (f : A →* G) (hf : ∀ x, w (f x) = u x) :
    ∃ Q : Vec → Vec, Aff Q n ∧ ∀ z, Q (up z) = up (shift B C f z) := by
  have aux (i : ℕ) : ∃ g : Vec → ℚ,
      (∃ a : ℚ, a ≠ 0 ∧ Pol (coords i) (fun x => g x - a * x i)) ∧
      (n < i → ∀ x, g x = x i) ∧ ∀ z, g (up z) = up (shift B C f z) i := by
    by_cases hi : n < i
    · refine ⟨fun x => x i,⟨1,one_ne_zero,?_⟩,fun _ _ => rfl,?_⟩
      · simp only [one_mul,sub_self]; exact Pol.const _
      · intro z
        have h (x : G) := C.above x i (lt_of_le_of_lt (hw.bounded x) hi)
        simp [up,shift,h]
    · obtain ⟨a,ne,h⟩ := shift_pol sr hu hw B C f hf i
      obtain ⟨g,hg,hz⟩ := extend_pol h
      refine ⟨fun x => g x + a * x i,⟨a,ne,?_⟩,fun e => (hi e).elim,?_⟩
      · simpa only [add_sub_cancel_right] using hg
      · intro z
        simp only [hz,up,sub_add_cancel]
  choose g pol above grid using aux
  exact ⟨fun x i => g i x,⟨pol,above⟩,fun z => funext (fun i => grid i z)⟩

end K814
