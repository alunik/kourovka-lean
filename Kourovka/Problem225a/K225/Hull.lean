import K225.Defs
import K225.Power

/-! Convex hull of one positive element and its real character. -/
set_option autoImplicit false
namespace K225
variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
variable {t : G}

def hull (_ht : 1 < t) : Subgroup G where
  carrier := {x | ∃ n : ℕ, x ≤ t ^ n ∧ x⁻¹ ≤ t ^ n}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, h, h'⟩ ⟨n, k, k'⟩
    refine ⟨m + n, ?_, ?_⟩
    · rw [pow_add]
      exact mul_le_mul' h k
    · rw [mul_inv_rev, Nat.add_comm, pow_add]
      exact mul_le_mul' k' h'
  inv_mem' := by
    rintro x ⟨m, h, h'⟩
    exact ⟨m, h', by simpa using h⟩

theorem mem_hull (ht : 1 < t) : t ∈ hull ht :=
  ⟨1, by simp, by simpa using (inv_le_one'.mpr ht.le).trans ht.le⟩

private theorem conj_mono (g : G) : Monotone (MulAut.conj g) := by
  intro x y h
  simp only [MulAut.conj_apply]
  exact mul_le_mul_left (mul_le_mul_right h g) _

private theorem hull_between (ht : 1 < t) {a b : G} (h : 1 ≤ a) (hab : a ≤ b)
    (hb : b ∈ hull ht) : a ∈ hull ht := by
  obtain ⟨n, hn, _⟩ := hb
  exact ⟨n, hab.trans hn, (inv_le_one'.mpr h).trans (one_le_pow_of_one_le' ht.le n)⟩

theorem hull_compat (ht : 1 < t) : Compatible {x : G | 1 < x} (hull ht) := by
  intro x hx ho y hy
  change 1 < x * y
  have h : y⁻¹ < x := lt_of_not_ge fun hn =>
    ho (hull_between ht (le_of_lt hx) hn ((hull ht).inv_mem hy))
  simpa using (mul_lt_mul_left h y)

private theorem hull_dom (ht : 1 < t) (g : G)
    (hg : MulAut.conj g t ∈ hull ht) : hull ht ≤ translate (hull ht) g := by
  rintro x ⟨n, hn, hn'⟩
  change MulAut.conj g x ∈ hull ht
  rcases le_total 1 x with h | h
  · apply hull_between ht (by simpa using conj_mono g h) (conj_mono g hn)
    rw [map_pow]
    exact (hull ht).pow_mem hg _
  · have hx : MulAut.conj g (x⁻¹) ∈ hull ht := by
      apply hull_between ht (by simpa using conj_mono g (one_le_inv'.mpr h)) (conj_mono g hn')
      rw [map_pow]
      exact (hull ht).pow_mem hg _
    simpa only [map_inv, inv_inv] using (hull ht).inv_mem hx

private theorem hull_cofinal (ht : 1 < t) {g x : G}
    (hx : x ∈ translate (hull ht) g) (hx' : ∃ n : ℕ, t ≤ x ^ n) :
    hull ht ≤ translate (hull ht) g := by
  obtain ⟨n, hn⟩ := hx'
  apply hull_dom ht g
  apply hull_between ht (by simpa using conj_mono g ht.le) (conj_mono g hn)
  rw [map_pow]
  exact (hull ht).pow_mem hx n

private theorem hull_move (ht : 1 < t) {g : G} (hg : translate (hull ht) g = hull ht)
    {x : G} (hx : ∃ n : ℕ, t ≤ x ^ n) : ∃ n : ℕ, t ≤ (MulAut.conj g x) ^ n := by
  obtain ⟨n, hn⟩ := hx
  have he : (MulAut.conj g).symm t ∈ translate (hull ht) g := by
    change MulAut.conj g ((MulAut.conj g).symm t) ∈ hull ht
    rw [MulEquiv.apply_symm_apply]
    exact mem_hull ht
  rw [hg] at he
  obtain ⟨m, hm, _⟩ := he
  have h₁ : t ≤ (MulAut.conj g t) ^ m := by
    simpa only [MulEquiv.apply_symm_apply, map_pow] using conj_mono g hm
  have h₂ : MulAut.conj g t ≤ (MulAut.conj g x) ^ n := by simpa only [map_pow] using conj_mono g hn
  exact ⟨n * m, by rw [pow_mul]; exact h₁.trans (pow_le_pow_left' h₂ m)⟩

private theorem hull_rev (ht : 1 < t) {g : G} (hg : translate (hull ht) g = hull ht) :
    translate (hull ht) g⁻¹ = hull ht := by
  ext x
  have hh : (MulAut.conj g) (MulAut.conj g⁻¹ x) ∈ hull ht ↔
      MulAut.conj g⁻¹ x ∈ hull ht :=
    show MulAut.conj g⁻¹ x ∈ translate (hull ht) g ↔ _ from by rw [hg]
  have he : MulAut.conj g (MulAut.conj g⁻¹ x) = x := by
    simp only [MulAut.conj_apply]
    group
  rw [he] at hh
  exact hh.symm

theorem hull_character (ht : 1 < t) :
    ∃ f : G → ℝ, eligible (hull ht) f ∧ t ∈ saturation (hull ht) f ∧
      saturation (hull ht) f ⊆ {x : G | 1 < x} := by
  obtain ⟨f, add, pos⟩ := power_character (hull ht) t ht (fun _ hx => hx)
  have ft : 0 < f t := (pos t (mem_hull ht)).mpr ⟨1, by simp⟩
  refine ⟨f, ⟨add, ⟨t, mem_hull ht, ft⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg x hx
    have hx' := hg.le hx
    have hy := (translate (hull ht) g).inv_mem hx
    have hf : ¬ 0 < f x := fun h => hg.not_ge (hull_cofinal ht hx ((pos x hx').mp h))
    have hi : ¬ 0 < f (x⁻¹) := fun h =>
      hg.not_ge (hull_cofinal ht hy ((pos _ (hg.le hy)).mp h))
    have e₁ := add 1 (hull ht).one_mem 1 (hull ht).one_mem
    have e₂ := add x hx' x⁻¹ (hg.le hy)
    rw [one_mul] at e₁
    rw [mul_inv_cancel] at e₂
    linarith
  · intro g hg x hx
    have hmem : MulAut.conj g x ∈ hull ht :=
      show x ∈ translate (hull ht) g from by rwa [hg]
    rw [pos _ hmem, pos _ hx]
    refine ⟨fun h => ?_, hull_move ht hg⟩
    have h' := hull_move ht (hull_rev ht hg) h
    have e : MulAut.conj g⁻¹ (MulAut.conj g x) = x := by
      simp only [MulAut.conj_apply]
      group
    rwa [e] at h'
  · refine ⟨1, ?_, ?_⟩
    · change MulAut.conj (1 : G) t ∈ hull ht
      simpa using mem_hull ht
    · simpa using ft
  · rintro x ⟨g, hx, hpos⟩
    obtain ⟨n, hn⟩ := (pos _ (show MulAut.conj g x ∈ hull ht from hx)).mp hpos
    change 1 < x
    by_contra! h
    have hr : MulAut.conj g x ≤ 1 := by simpa using conj_mono g h
    exact ht.not_ge (hn.trans (by simpa using pow_le_pow_left' hr n))

end K225
