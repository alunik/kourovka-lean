import Width.Tree

/-! On any ball away from the origin we may use an arbitrary translation
supported inside the ball. This gives a double-coset factorization. -/
noncomputable section
namespace Width
open Classical

private def shifted (x y z : X) : X :=
  ⟨fun i => y.1 i * (x.1 i)⁻¹ * z.1 i, by
    obtain ⟨a,ha⟩ := x.2
    obtain ⟨b,hb⟩ := y.2
    obtain ⟨c,hc⟩ := z.2
    refine ⟨max (max a b) c, fun i hi => ?_⟩
    simp [ha i (by omega), hb i (by omega), hc i (by omega)]⟩

private def slide (r : ℕ) (x y z : X) : X :=
  if Agree r z x then shifted x y z else z

private theorem slide_top {r : ℕ} {x y : X} (h : Agree r x y) (z : X) :
    Agree r (slide r x y z) z := by
  intro i hi
  unfold slide
  split
  · simp [shifted, h i hi]
  · rfl

private theorem undo {r : ℕ} {x y : X} (h : Agree r x y) (z : X) :
    slide r y x (slide r x y z) = z := by
  by_cases hz : Agree r z x
  · have hz' : Agree r (slide r x y z) y :=
      fun i hi => (slide_top h z i hi).trans ((hz i hi).trans (h i hi))
    rw [slide, ite_eq_left hz', slide, ite_eq_left hz]
    apply Subtype.ext
    funext i
    simp [shifted, mul_assoc]
  · have hz' : ¬ Agree r z y := fun e => hz (fun i hi => (e i hi).trans (h i hi).symm)
    simp only [slide, ite_eq_right hz, ite_eq_right hz']

private def slidePerm (r : ℕ) (x y : X) (h : Agree r x y) : Equiv.Perm X where
  toFun := slide r x y
  invFun := slide r y x
  left_inv := undo h
  right_inv := undo (x := y) (y := x) (fun i hi => (h i hi).symm)

private theorem slide_pres (r : ℕ) (x y : X) (h : Agree r x y) :
    Pres (slidePerm r x y h) := by
  intro n z w hzw
  change Agree n (slide r x y z) (slide r x y w) ∧
    ((slide r x y z).1 n)⁻¹ * (slide r x y w).1 n = _
  by_cases hn : r < n
  · exact ⟨fun i hi => (slide_top h z i (hn.trans hi)).trans ((hzw i hi).trans
        (slide_top h w i (hn.trans hi)).symm),
      by rw [slide_top h z n hn, slide_top h w n hn]⟩
  have iff' : Agree r z x ↔ Agree r w x :=
    ⟨fun hz i hi => (hzw i (by omega)).symm.trans (hz i hi),
     fun hw i hi => (hzw i (by omega)).trans (hw i hi)⟩
  by_cases hz : Agree r z x
  · simp only [slide, ite_eq_left hz, ite_eq_left (iff'.mp hz)]
    constructor
    · intro i hi
      simp only [shifted, hzw i hi]
    · simp [shifted, mul_assoc]
  · simp only [slide, ite_eq_right hz, ite_eq_right (mt iff'.mpr hz)]
    exact ⟨hzw, trivial⟩

theorem factor (p g : G) (r : ℕ) (hg : Low r (g.val o)) (hp : ¬ Low r (p.val o)) :
    ∃ b ∈ B, ∃ c ∈ B, g = p⁻¹ * b * p * c := by
  let x := p.val o
  let y := p.val (g.val o)
  have h : Agree r x y := (keep p r o (g.val o) (fun i hi => (hg i hi).symm)).1
  let b : G := ⟨slidePerm r x y h, slide_pres r x y h,
    slide_pres r y x (fun i hi => (h i hi).symm)⟩
  have hb : b ∈ B := by
    have e : ¬ Agree r o x := fun e => hp (fun i hi => (e i hi).symm)
    change slide r x y o = o
    exact ite_eq_right e
  have hb' : b.val x = y := by
    change slide r x y x = y
    have e : Agree r x x := fun _ _ => rfl
    rw [slide, ite_eq_left e]
    apply Subtype.ext
    funext i
    simp [shifted]
  let a := p⁻¹ * b * p
  have ha : a.val o = g.val o := by
    change p.val⁻¹ (b.val x) = g.val o
    rw [hb']
    exact Equiv.symm_apply_apply p.val _
  refine ⟨b, hb, a⁻¹ * g, ?_, (mul_inv_cancel_left a g).symm⟩
  change a.val⁻¹ (g.val o) = o
  exact Equiv.Perm.inv_eq_iff_eq.mpr ha.symm

end Width
