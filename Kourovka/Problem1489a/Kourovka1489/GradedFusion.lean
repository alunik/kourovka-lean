import Kourovka1489.GradedMod
import Kourovka1489.DoubleCriterion

/-!
# Class fusion in the graded Lie algebra

A fused step with a nontrivial predecessor has elementary target. We choose
an element of order p in its predecessor and use the surjective bracket.
This works even for adjacent doubles. The group indices here start at zero,
the Lie degrees at one.
-/

namespace Kourovka1489.Graded

open Finset
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p i b : ℕ} {f : ℕ → ℕ}
  [Fact p.Prime]

/-- The group commutator statement, projected to the integral graded group. -/
theorem symb_onto_of_fusion (hG : IsPGroup p G)
    (he : Nat.card (ConjClasses («prefix» G (i+2))) =
      Nat.card (ConjClasses («prefix» G (i+1))) + p^width G p (i+1) - 1)
    {y : G} (hy : y ∈ gamma G i) (hyn : y ∉ gamma G (i+1))
    {t : G} (ht : t ∈ gamma G (i+1)) :
    ∃ x : G, ⁅symb hy, symb (show x ∈ gamma G 0 from Subgroup.mem_top x)⁆ = symb ht := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, hx⟩ := prefix_commutator_mod G hp hG he hyn ht
  refine ⟨x, ?_⟩
  have hx₀ : x ∈ gamma G 0 := Subgroup.mem_top _
  rw [lie_symb hy hx₀, symb_eq_iff]
  exact QuotientGroup.eq.mp (QuotientGroup.eq_iff_div_mem.mpr hx)

/-- A group layer mapping onto the next by every nonidentity bracket
forces the next layer to be elementary. -/
theorem elementary_of_fusion (hG : IsPGroup p G) (hi : i < Group.nilpotencyClass G)
    (he : Nat.card (ConjClasses («prefix» G (i+2))) =
      Nat.card (ConjClasses («prefix» G (i+1))) + p^width G p (i+1) - 1) :
    Elementary G p (i+1) := by
  have hp : p.Prime := Fact.out
  have hd : p ∣ Nat.card (Gr G i) := by
    change p ∣ Nat.card (layer G i)
    rw [layer_card G hp hG i]
    exact dvd_pow_self p (width_pos G hp hG hi).ne'
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' p hd
  have hne : a ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at ha
    exact hp.ne_one ha.symm
  obtain ⟨y, hy, rfl⟩ := proj_surjective a
  have hyn : y ∉ gamma G (i+1) := by
    intro h
    apply hne
    apply DirectSum.of_injective (β := Gr G) i
    rw [map_zero]
    exact (symb_eq_zero hy).mpr h
  have hpz : p • symb hy = 0 := by
    rw [symb, ← map_nsmul, ← ha, addOrderOf_nsmul_eq_zero, map_zero]
  rw [elementary_iff]
  intro t ht
  obtain ⟨x, hx⟩ := symb_onto_of_fusion hG he hy hyn ht
  rw [← hx, ← nsmul_lie, hpz, zero_lie]

/-- Class fusion descends to the Lie algebra over the prime field. -/
theorem cover_of_fusion (hG : IsPGroup p G)
    (he : Nat.card (ConjClasses («prefix» G (i+2))) =
      Nat.card (ConjClasses («prefix» G (i+1))) + p^width G p (i+1) - 1) :
    ∀ v ∈ W G p (i+1), v ≠ 0 → ∀ w ∈ W G p (i+2),
      ∃ e, ⁅v, gen G p e⁆ = w := by
  intro v hv hne w hw
  obtain ⟨y, hy, rfl⟩ := (mem_W_iff _).mp hv
  obtain ⟨t, ht, rfl⟩ := (mem_W_iff _).mp hw
  have hyn : y ∉ gamma G (i+1) := by
    intro h
    exact hne (by rw [(symb_eq_zero hy).mpr h, map_zero])
  obtain ⟨x, hx⟩ := symb_onto_of_fusion hG he hy hyn ht
  refine ⟨first p x, ?_⟩
  have hx₀ : x ∈ gamma G 0 := Subgroup.mem_top _
  change ⁅reduce G p (symb hy), reduce G p (symb hx₀)⁆ = _
  rw [reduce_lie, hx]

/-- Every free double of degree at least two survives reduction modulo p. -/
theorem elementary_free_double (hG : IsPGroup p G) (hf : Profile G p f)
    (hi : 1 ≤ i) (hd : i ∈ doublesAt G p f b) : Elementary G p i := by
  have hp : p.Prime := Fact.out
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨ha, hb, hw⟩ := (mem_filter.mp hd).2
    have hcl := mem_range.mp (mem_filter.mp (mem_filter.mp hd).1).1
    exact elementary_of_fusion hG (by omega) (free_double G hp hf (hb.trans ha.symm) hw)

theorem finrank_free_double (hG : IsPGroup p G) (hf : Profile G p f)
    (hi : 1 ≤ i) (hd : i ∈ doublesAt G p f b) :
    Module.finrank (ZMod p) (W G p (i+1)) = 2 := by
  rw [finrank_eq_width hG (elementary_free_double hG hf hi hd)]
  exact (mem_filter.mp hd).2.2.2

theorem cover_gen_free_double (hG : IsPGroup p G) (hf : Profile G p f)
    (hi : 1 ≤ i) (hd : i ∈ doublesAt G p f b) :
    ∀ v ∈ W G p i, v ≠ 0 → ∀ w ∈ W G p (i+1), ∃ e, ⁅v, gen G p e⁆ = w := by
  have hp : p.Prime := Fact.out
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨ha, hb, hw⟩ := (mem_filter.mp hd).2
    exact cover_of_fusion hG (free_double G hp hf (hb.trans ha.symm) hw)

/-- The incoming bracket reaches every element of a free double. -/
theorem cover_free_double (hG : IsPGroup p G) (hf : Profile G p f)
    (hi : 1 ≤ i) (hd : i ∈ doublesAt G p f b) :
    ∀ v ∈ W G p i, v ≠ 0 → ∀ w ∈ W G p (i+1), ∃ x ∈ W G p 1, ⁅v,x⁆ = w := by
  intro v hv hn w hw
  obtain ⟨e, he⟩ := cover_gen_free_double hG hf hi hd v hv hn w hw
  exact ⟨e.val, e.property, he⟩

/-- A genuine singleton component has a nonzero vector modulo p. -/
theorem exists_ne_zero_of_singleton (hG : IsPGroup p G) (hw : width G p i = 1) :
    ∃ w ∈ W G p (i+1), w ≠ 0 := by
  have hp : p.Prime := Fact.out
  let : Group.IsNilpotent G := hG.isNilpotent
  have he : Nat.card (W G p (i+1)) = p := by
    rw [card_W_eq hp hG (elementary_of_line hp hG hw), hw, pow_one]
  have : Nontrivial (W G p (i+1)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [he]; exact hp.one_lt)
  obtain ⟨w, hn⟩ := exists_ne (0 : W G p (i+1))
  exact ⟨w.val, w.property, fun h => hn (Subtype.ext h)⟩

/-- A free singleton immediately after a free double is a fusion step,
since the previous order exponent is even. -/
theorem cover_gen_after_double (hG : IsPGroup p G) (hf : Profile G p f)
    (hd : i ∈ doublesAt G p f b)
    (hw : width G p (i+1) = 1) (hfree : f (i+2) = f (i+1)) :
    ∀ v ∈ W G p (i+1), v ≠ 0 → ∀ w ∈ W G p (i+2), ∃ e, ⁅v, gen G p e⁆ = w := by
  have hp : p.Prime := Fact.out
  have heven : level G p (i+1) % 2 = 0 := by
    rw [level_succ, (mem_filter.mp hd).2.2.2]
    have := even_at_double G hp hG hf hd
    omega
  exact cover_of_fusion hG (free_odd G hp hf hfree hw heven)

theorem detect_gen_free_double (hG : IsPGroup p G) (hf : Profile G p f)
    (hd : i ∈ doublesAt G p f b)
    (hw : width G p (i+1) = 1) (hfree : f (i+2) = f (i+1)) :
    ∀ v ∈ W G p (i+1), v ≠ 0 → ∃ e, ⁅v, gen G p e⁆ ≠ 0 := by
  intro v hv hv₀
  obtain ⟨w, hw', hn⟩ := exists_ne_zero_of_singleton hG hw
  obtain ⟨e, he⟩ := cover_gen_after_double hG hf hd hw hfree v hv hv₀ w hw'
  exact ⟨e, he ▸ hn⟩

theorem detect_free_double (hG : IsPGroup p G) (hf : Profile G p f)
    (hd : i ∈ doublesAt G p f b)
    (hw : width G p (i+1) = 1) (hfree : f (i+2) = f (i+1)) :
    ∀ v ∈ W G p (i+1), v ≠ 0 → ∃ x ∈ W G p 1, ⁅v,x⁆ ≠ 0 := by
  intro v hv hv₀
  obtain ⟨e, he⟩ := detect_gen_free_double hG hf hd hw hfree v hv hv₀
  exact ⟨e.val, e.property, he⟩

/-- A singleton successor forces at least one nonvanishing transition,
with no fusion requirement. -/
theorem active_of_singleton (hG : IsPGroup p G) (hw : width G p (i+1) = 1) :
    ∃ v ∈ W G p (i+1), ∃ x ∈ W G p 1, ⁅v,x⁆ ≠ 0 := by
  obtain ⟨w, hw', hn⟩ := exists_ne_zero_of_singleton hG hw
  by_contra! h
  have hbot : W G p (i+1+1) ≤ ⊥ := by
    rw [(generated G p).next (i+1) (by omega)]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, e, rfl⟩
    exact (Submodule.mem_bot (ZMod p)).mpr (h v hv e.val e.property)
  exact hn ((Submodule.mem_bot (ZMod p)).mp (hbot hw'))

end Kourovka1489.Graded
