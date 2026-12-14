import K739.Defs

/-!
Restricting crossed homomorphisms to the kernel, averaging over the quotient,
and inducing a rational character of the kernel to the regular representation.
-/

noncomputable section
open scoped BigOperators
open Equiv
namespace K739

/-- The structure theorem detects an infinite finitely generated abelianization
by a nonzero rational character. -/
private theorem finite_ab_of_no_char (H : Type) [Group H] [Group.FG H]
    (hz : ∀ χ : H → ℚ, (∀ x y, χ (x * y) = χ x + χ y) → ∀ x, χ x = 0) :
    Finite (Abelianization H) := by
  classical
  have : Group.FG (Abelianization H) := QuotientGroup.fg (commutator H)
  obtain ⟨ι, j, fi, fj, p, hp, e, ⟨d⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod (Abelianization H)
  cases isEmpty_or_nonempty j with
  | inl he =>
    have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    exact Finite.of_equiv _ d.symm.toEquiv
  | inr hj =>
    obtain ⟨i⟩ := hj
    let χ (x : H) : ℚ := (((d (Abelianization.of x)).1 i).toAdd : ℤ)
    have hχ : ∀ x y, χ (x * y) = χ x + χ y := by
      intro x y
      simp [χ]
    have onto : Function.Surjective (Abelianization.of : H →* Abelianization H) :=
      QuotientGroup.mk'_surjective (commutator H)
    obtain ⟨x, hx⟩ := onto (d.symm (fun _ => Multiplicative.ofAdd (1 : ℤ), 1))
    have h := hz χ hχ x
    simp [χ, hx] at h

variable {G X : Type} [Group G]

/-- A crossed homomorphism restricts to an ordinary homomorphism on the kernel. -/
private theorem vanish_kernel (q : G →* Perm X) (hf : Finite (Abelianization q.ker))
    (c : G → V X) (hc : Cross q c) (n : q.ker) : c n.val = 0 := by
  have h1 : c 1 = 0 := by
    have h := hc 1 1
    simpa using h
  let f : q.ker →* Multiplicative (V X) :=
    { toFun := fun x => Multiplicative.ofAdd (c x.val)
      map_one' := by
        change Multiplicative.ofAdd (c 1) = 1
        rw [h1]
        rfl
      map_mul' := by
        intro x y
        change Multiplicative.ofAdd (c (x.val * y.val)) = _
        rw [hc, MonoidHom.mem_ker.mp x.property, act_one]
        rfl }
  have h : Abelianization.lift f (Abelianization.of n) = 1 := by
    apply (pow_eq_one_iff_left (orderOf_pos (Abelianization.of n)).ne').mp
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  exact congrArg Multiplicative.toAdd h

variable [Fintype X]

/-- Finite kernel abelianization suffices for principality, without detection. -/
theorem finite_principal (q : G →* Perm X) (hf : Finite (Abelianization q.ker)) :
    AllPrincipal q := by
  classical
  intro c hc
  have desc : ∀ x y, q x = q y → c x = c y := by
    intro x y hxy
    have h : x / y ∈ q.ker := (q.div_mem_ker_iff).mpr hxy
    have h0 : c (x / y) = 0 := vanish_kernel q hf c hc ⟨x / y, h⟩
    calc
      c x = c (x / y * y) := by rw [div_mul_cancel]
      _ = c y := by rw [hc, h0, MonoidHom.mem_ker.mp h, act_one, zero_add]
  choose l hl using q.rangeRestrict_surjective
  have hl' (h : q.range) : q (l h) = h.val := congrArg Subtype.val (hl h)
  refine ⟨fun v => (∑ h : q.range, c (l h) v) / Fintype.card q.range, ?_⟩
  intro g
  funext v
  let w := push (q g)⁻¹ v
  have hr :
      (∑ h : q.range, c (l h) v) =
        (Fintype.card q.range : ℚ) * c g v + ∑ h : q.range, c (l h) w := by
    calc
      _ = ∑ h : q.range, c (l (q.rangeRestrict g * h)) v :=
        (Equiv.sum_comp (Equiv.mulLeft (q.rangeRestrict g)) (fun h => c (l h) v)).symm
      _ = ∑ h : q.range, (c g v + c (l h) w) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have he : q (l (q.rangeRestrict g * h)) = q (g * l h) := by
          rw [hl', map_mul, hl']
          rfl
        rw [desc _ _ he, hc]
        rfl
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  change c g v = (∑ h : q.range, c (l h) v) / Fintype.card q.range -
    (∑ h : q.range, c (l h) w) / Fintype.card q.range
  have hn : (Fintype.card q.range : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hr]
  field_simp
  ring

open Classical in
/-- Send the regular representation to the array representation by summing over
the fibers of the orbit map at a pair. -/
private def orbitSum (q : G →* Perm X) (v : X × X) (f : q.range → ℚ) : V X :=
  fun w => ∑ h : q.range, if push h.val v = w then f h else 0

private theorem orbitSum_add (q : G →* Perm X) (v : X × X) (f k : q.range → ℚ) :
    orbitSum q v (f + k) = orbitSum q v f + orbitSum q v k := by
  classical
  funext w
  simp only [orbitSum, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  split <;> simp

private theorem orbitSum_translate (q : G →* Perm X) (v : X × X) (a : q.range)
    (f : q.range → ℚ) :
    orbitSum q v (fun h => f (a⁻¹ * h)) = act a.val (orbitSum q v f) := by
  classical
  funext w
  unfold act orbitSum
  refine Fintype.sum_bijective (a⁻¹ * ·) (Group.mulLeft_bijective _) _ _ fun h => ?_
  have he : push h.val v = w ↔ push (a⁻¹ * h).val v = push a.val⁻¹ w := by
    constructor
    · rintro rfl
      rfl
    · intro hh
      simpa [push] using congrArg (push a.val) hh
  exact if_congr he rfl rfl

/-- If every crossed homomorphism on pairs is principal, then detection forces
every regular crossed homomorphism to vanish on the kernel. -/
private theorem regular_vanish (q : G →* Perm X) (hd : Detect q) (ha : AllPrincipal q)
    (c : G → q.range → ℚ)
    (hc : ∀ g k h, c (g * k) h = c g h + c k ((q.rangeRestrict g)⁻¹ * h))
    (n : q.ker) : c n.val = 0 := by
  classical
  apply hd
  intro v w
  have hpair : Cross q (fun g => orbitSum q v (c g)) := by
    intro g k
    have he : c (g * k) = c g + fun h => c k ((q.rangeRestrict g)⁻¹ * h) :=
      funext (hc g k)
    dsimp only
    rw [he, orbitSum_add, orbitSum_translate]
    rfl
  obtain ⟨z, hz⟩ := ha _ hpair
  have hzero : orbitSum q v (c n.val) = 0 := by
    dsimp only at hz
    rw [hz, MonoidHom.mem_ker.mp n.property, act_one, sub_self]
  exact congrFun hzero w

/-- Choose normalized lifts of the finite quotient and use them to induce
an arbitrary rational character of the kernel. -/
private theorem no_char_ker (q : G →* Perm X) (hd : Detect q) (ha : AllPrincipal q)
    (χ : q.ker → ℚ) (hχ : ∀ x y, χ (x * y) = χ x + χ y) (n : q.ker) : χ n = 0 := by
  classical
  have hrep : ∀ h : q.range, ∃ x : G, q x = h.val ∧ (h = 1 → x = 1) := by
    intro h
    by_cases h1 : h = 1
    · subst h
      exact ⟨1, map_one q, fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := h.property
      exact ⟨x, hx, fun he => (h1 he).elim⟩
  choose l hl hl1 using hrep
  let step (g : G) (h : q.range) : q.ker :=
    ⟨(l h)⁻¹ * g * l ((q.rangeRestrict g)⁻¹ * h), by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hl, hl]
      simp [mul_assoc]⟩
  have hm (g k : G) (h : q.range) :
      step (g * k) h = step g h * step k ((q.rangeRestrict g)⁻¹ * h) := by
    apply Subtype.ext
    simp [step, mul_assoc]
  let c (g : G) (h : q.range) := χ (step g h)
  have hc : ∀ g k h, c (g * k) h = c g h + c k ((q.rangeRestrict g)⁻¹ * h) := by
    intro g k h
    simp only [c, hm, hχ]
  have hzero := congrFun (regular_vanish q hd ha c hc n) 1
  have hn : q.rangeRestrict n.val = 1 := Subtype.ext (MonoidHom.mem_ker.mp n.property)
  have hs : step n.val 1 = n := by
    apply Subtype.ext
    simp [step, hn, hl1 1 rfl]
  change χ (step n.val 1) = 0 at hzero
  rwa [hs] at hzero

/-- Detection by ordered pairs reduces the finiteness problem for the kernel
abelianization to principality on the rational arrays. -/
theorem regular_iff {G X : Type} [Group G] [Group.FG G] [Fintype X]
    (q : G →* Perm X) (hd : Detect q) : Finite (Abelianization q.ker) ↔ AllPrincipal q := by
  classical
  exact ⟨finite_principal q, fun ha => finite_ab_of_no_char q.ker (no_char_ker q hd ha)⟩

end K739
