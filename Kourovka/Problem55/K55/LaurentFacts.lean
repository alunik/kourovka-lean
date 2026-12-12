import K55.LaurentTower

/-! Elementary properties of the successive coefficient rings. -/

noncomputable section
namespace K55.Laurent

variable {K ι : Type} [Field K]

theorem fractions_closure {s : Set K} {R : Subring K}
    (hs : ∀ x ∈ s, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b)
    (x : K) (hx : x ∈ Subfield.closure s) :
    ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b := by
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hs x hx
  | one => exact ⟨1, R.one_mem, 1, R.one_mem, one_ne_zero, (div_one _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,hb0,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,hd0,rfl⟩ := hy
    exact ⟨_, R.add_mem (R.mul_mem ha hd) (R.mul_mem hb hc), _, R.mul_mem hb hd,
      mul_ne_zero hb0 hd0, div_add_div _ _ hb0 hd0⟩
  | neg x _ hx =>
    obtain ⟨a,ha,b,hb,hb0,rfl⟩ := hx
    exact ⟨_, R.neg_mem ha, b, hb, hb0, (neg_div _ _).symm⟩
  | inv x _ hx =>
    obtain ⟨a,ha,b,hb,hb0,rfl⟩ := hx
    by_cases h : a = 0
    · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by simp [h]⟩
    exact ⟨b, hb, a, ha, h, inv_div _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,hb0,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,hd0,rfl⟩ := hy
    exact ⟨_, R.mul_mem ha hc, _, R.mul_mem hb hd, mul_ne_zero hb0 hd0, div_mul_div_comm ..⟩

theorem noetherian_closure (R : Subring K) [IsNoetherianRing R] {s : Set K}
    (hs : s.Finite) : IsNoetherianRing (Subring.closure ((R : Set K) ∪ s)) := by
  have hr : Set.range (algebraMap R K) = (R : Set K) := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [← hr, ← Algebra.adjoin_eq_ring_closure]
  have : Algebra.FiniteType R (Algebra.adjoin R s) := Algebra.FiniteType.adjoin_of_finite hs
  exact Algebra.FiniteType.isNoetherianRing R (Algebra.adjoin R s)

variable {τ : ι → RingAut K} {E : Subfield K} {R : Subring K}

theorem Tower.inc (h : Tower τ E R) : ∀ {x}, x ∈ R → x ∈ E := by
  induction h with
  | base => exact fun h => h
  | @step E R _ t _ _ ih =>
    let F := Subfield.closure ((E : Set K) ∪ {t})
    have ht : t ∈ F := Subfield.subset_closure (Or.inr rfl)
    suffices Subring.closure ((R : Set K) ∪ {t,t⁻¹}) ≤ F.toSubring from this
    apply Subring.closure_le.mpr
    rintro x (hx | rfl | rfl)
    · exact Subfield.subset_closure (Or.inl (ih hx))
    · exact ht
    · exact F.inv_mem ht

theorem Tower.noetherian (h : Tower τ E R) : IsNoetherianRing R := by
  induction h with
  | base E => exact inferInstanceAs (IsNoetherianRing E)
  | @step E R _ t _ _ ih => exact noetherian_closure R (Set.toFinite _)

theorem Tower.fractions (h : Tower τ E R) :
    ∀ x ∈ E, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b := by
  induction h with
  | base E => exact fun x hx => ⟨x, hx, 1, E.one_mem, one_ne_zero, (div_one _).symm⟩
  | @step E R _ t _ _ ih =>
    let T := Subring.closure ((R : Set K) ∪ {t,t⁻¹})
    have hinc : R ≤ T := fun _ hx => Subring.subset_closure (Or.inl hx)
    apply fractions_closure
    rintro x (hx | rfl)
    · obtain ⟨a,ha,b,hb,hb0,he⟩ := ih x hx
      exact ⟨a,hinc ha,b,hinc hb,hb0,he⟩
    · exact ⟨_,Subring.subset_closure (Or.inr (Or.inl rfl)),1,T.one_mem,
        one_ne_zero,(div_one _).symm⟩

theorem Tower.fractionRing (h : Tower τ E R) : IsFractionRing (R.comap E.subtype) E := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,ha,b,hb,_,he⟩ := h.fractions z z.property
  exact ⟨⟨⟨a,h.inc ha⟩,ha⟩,⟨⟨b,h.inc hb⟩,hb⟩,Subtype.ext he⟩

end K55.Laurent
