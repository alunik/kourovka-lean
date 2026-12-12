import K2047.Cantor
import K2047.Borel

noncomputable section
open Set MeasureTheory
namespace K2047

/-- Send a whole half of the bit space inside any prescribed prefix, keeping
the line component invariant. -/
private theorem place (f : Gen) (hf : prefixes f) (b : Bool) (x : Bits) (n : ℕ) :
    ∃ g : G, (FreeGroup.lift f g) ⁻¹' L = L ∧
      ∀ y : Bits, y 0 = b → ∃ z : Bits, FreeGroup.lift f g (.inr y) = .inr z ∧
        z 0 = (if n = 0 then b else x 0) ∧ z ∈ PiNat.cylinder x n := by
  induction n generalizing x with
  | zero =>
    refine ⟨1, by rw [map_one]; rfl, fun y hy => ⟨y, by rw [map_one]; rfl, hy, ?_⟩⟩
    simp
  | succ n ih =>
    obtain ⟨g,hg,h⟩ := ih (fun i => x (i+1))
    let d := if n = 0 then b else x 1
    refine ⟨FreeGroup.of (.inl (d,x 0)) * g, ?_, ?_⟩
    · rw [map_mul, FreeGroup.lift_apply_of]
      change FreeGroup.lift f g ⁻¹' (f (.inl (d,x 0)) ⁻¹' L) = L
      rw [hf.2, hg]
    intro y hy
    obtain ⟨z,hz,hd,hc⟩ := h y hy
    refine ⟨prep (x 0) z, ?_, by simp [prep], ?_⟩
    · rw [map_mul, FreeGroup.lift_apply_of]
      change f _ (FreeGroup.lift f g (.inr y)) = _
      rw [hz, hf.1 d (x 0) z hd]
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact PiNat.mem_cylinder_iff.mp hc i (Nat.lt_of_succ_lt_succ hi)

theorem squeeze_of_prefixes (f : Gen) (hf : prefixes f) : squeeze (FreeGroup.lift f) := by
  intro W ho hn hb b
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y, rfl⟩ := hb hx
  obtain ⟨n,hc⟩ := open_cyl (ho.preimage continuous_inr) (x := y) hx
  obtain ⟨g,hg,h⟩ := place f hf b y n
  refine ⟨g,hg,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨z,hz,_,hn⟩ := h a ha
  rw [hz]
  exact hc hn

/-- The cylinders determined by the position of the first one are disjoint. -/
theorem small_open (μ : ProbabilityMeasure X) (ε : ℝ) (he : 0 < ε) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ B ∧ (μ : Measure X).real W < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/ε)
  have hlt : 1 < (n : ℝ) * ε := (div_lt_iff₀ he).mp hn
  let a (i : Fin n) : Bits := fun k => decide (k = i.val)
  let U (i : Fin n) : Set X := Sum.inr '' PiNat.cylinder (a i) (i.val+1)
  have op (i) : IsOpen (U i) := isOpenMap_inr _ (PiNat.isOpen_cylinder _ _ _)
  have ne (i) : (U i).Nonempty := ⟨.inr (a i), a i, PiNat.self_mem_cylinder _ _, rfl⟩
  have sub (i) : U i ⊆ B := image_subset_range _ _
  have sep (i j : Fin n) (h : i < j) : Disjoint (U i) (U j) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    obtain rfl := Sum.inr.inj hxy
    have h₁ := PiNat.mem_cylinder_iff.mp hx i.val (Nat.lt_succ_self _)
    have h₂ := PiNat.mem_cylinder_iff.mp hy i.val (Nat.lt_succ_of_lt h)
    have hij : i.val ≠ j.val := ne_of_lt h
    simpa [a,hij] using h₁.symm.trans h₂
  have dis : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact sep i j h
    · exact (sep j i h).symm
  by_contra! bad
  have lim : (μ : Measure X).real (⋃ i, U i) ≤ 1 := by
    simp
  rw [measureReal_iUnion_fintype dis (fun i => (op i).measurableSet)] at lim
  apply hlt.not_ge
  calc
    (n : ℝ) * ε = ∑ _i : Fin n, ε := by simp
    _ ≤ ∑ i : Fin n, (μ : Measure X).real (U i) :=
      Finset.sum_le_sum fun i _ => bad _ (op i) (ne i) (sub i)
    _ ≤ 1 := lim

end K2047
