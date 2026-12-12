import Arnautov.Rows
import Arnautov.Linear

/-! The first action moves points. The second moves finite perturbations of f. -/
noncomputable section
namespace Arnautov

theorem first_cosets (n : ℕ) (g : G) (hg : g ∈ A n) (hg' : g ∉ B n)
    (h : G) (hh : h ∈ A n) (hh' : h ∉ B n) :
    ∃ l ∈ B n, ∃ r ∈ B n, h = l * g * r := by
  have head (a : G) (ha : a ∈ A n) : ∀ i < n, a.val 0 i = 0 := by
    change Off (Set.Iio n) a.val at ha
    exact fun i hi => ha.1 i hi 0
  obtain ⟨u, hu, hun, hu0, hur⟩ := move_vec n (g.val 0) (h.val 0)
    (head g hg) (head h hh) (fun he => hg' ⟨hg, he⟩) (fun he => hh' ⟨hh, he⟩)
  let l : G := ⟨u, hu⟩
  have hl : l ∈ A n := hun
  refine ⟨l, ⟨hl, hu0⟩, (l * g)⁻¹ * h, ⟨?_, ?_⟩, ?_⟩
  · exact (A n).mul_mem ((A n).inv_mem ((A n).mul_mem hl hg)) hh
  · change (l * g).val.symm (h.val 0) = 0
    exact (l * g).val.symm_apply_eq.mpr hur.symm
  · rw [mul_inv_cancel_left]

def delta (g : G) : V →ₗ[ℚ] ℚ := (f.comp g.val.linear.toLinearMap) - f

theorem delta_apply {g : G} (hg : g ∈ L) (x : V) :
    delta g x = f (g.val x) - f x := by
  have h : g.val x = g.val.linear x := by
    have ha : g.val (x + 0) = g.val.linear x + g.val 0 := g.val.map_vadd 0 x
    rw [show g.val 0 = 0 from hg, add_zero, add_zero] at ha
    exact ha
  rw [h]
  rfl

private theorem delta_ne {n : ℕ} {g : G} (hg : g ∈ B n) (hg' : g ∉ H n) :
    delta g ≠ 0 := by
  intro he
  apply hg'
  refine ⟨hg, fun x => sub_eq_zero.mp ?_⟩
  rw [← delta_apply (show g ∈ L from hg.2), he]
  rfl

private theorem delta_off {g : G} {S : Set ℕ} (hg : Off S g.val) (i : ℕ) (hi : i ∈ S) :
    delta g (e i) = 0 := by
  change f (g.val.linear (e i)) - f (e i) = 0
  rw [hg.2 i hi, sub_self]

theorem second_cosets (n : ℕ) (g : G) (hg : g ∈ B n) (hg' : g ∉ H n)
    (h : G) (hh : h ∈ B n) (hh' : h ∉ H n) :
    ∃ l ∈ H n, ∃ r ∈ H n, h = l * g * r := by
  obtain ⟨a, ha⟩ := (show Bdd g.val from g.property)
  obtain ⟨b, hb⟩ := (show Bdd h.val from h.property)
  obtain ⟨u, hu, hun, hu0, huf, hur⟩ := move_dual n (delta g) (delta h)
    (delta_off (g := g) (S := Set.Iio n) hg.1)
    (delta_off (g := h) (S := Set.Iio n) hh.1)
    ⟨max a b, fun i hi => ⟨delta_off ha i ((le_max_left a b).trans hi),
      delta_off hb i ((le_max_right a b).trans hi)⟩⟩
    (delta_ne hg hg') (delta_ne hh hh')
  let r : G := ⟨u, hu⟩
  have hr : r ∈ B n := ⟨hun, hu0⟩
  have hfr (x : V) : f ((g * r).val x) = f (h.val x) := by
    have he := hur x
    rw [delta_apply (g := g) hg.2, delta_apply (g := h) hh.2, huf] at he
    exact sub_left_injective (b := f x) he
  refine ⟨h * (g * r)⁻¹, ⟨?_, ?_⟩, r, ⟨hr, huf⟩, ?_⟩
  · exact (B n).mul_mem hh ((B n).inv_mem ((B n).mul_mem hg hr))
  · intro x
    change f (h.val ((g * r).val.symm x)) = f x
    rw [← hfr, AffineEquiv.apply_symm_apply]
  · rw [mul_assoc (h * (g * r)⁻¹), inv_mul_cancel_right]

theorem mover (n : ℕ) : ∃ g ∈ B n, g ∉ F := by
  obtain ⟨h, hb, ho, h0, x, hx⟩ := exists_mover n
  exact ⟨⟨h, hb⟩, ⟨ho, h0⟩, fun he => hx (he x)⟩

theorem no_shift {g : G} (hg : g ∈ L) (hf : g ∉ F) (k : ℕ) : g ∉ shifted (D k) := by
  rintro ⟨q, _, he⟩
  have hq := he 0
  rw [show g.val 0 = 0 from hg, map_zero, zero_add] at hq
  apply hf
  intro v
  rw [he, ← hq, add_zero]

end Arnautov
