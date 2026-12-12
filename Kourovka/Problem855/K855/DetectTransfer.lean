import K855.DetectBase

noncomputable section
namespace K855.RestrictedWreath
universe u
open scoped Classical Pointwise
variable {X T V : Type u} [Group X] [Group T] [Group V]

/-- Transfer a labelling along an injective map on a finite piece. -/
private def carry (R : Finset T) (f : T → V) (a : T → X) (v : V) : X :=
  if v ∈ f '' (R : Set T) then a (Function.invFunOn f (R : Set T) v) else 1

private theorem carry_eq {R : Finset T} {f : T → V} (h : Fits R f) (a : T → X)
    {t : T} (ht : t ∈ R) : carry R f a (f t) = a t := by
  have hm : f t ∈ f '' (R : Set T) := ⟨t, ht, rfl⟩
  simp only [carry, hm, ↓reduceIte, h.1.leftInvOn_invFunOn ht]

private theorem carry_ne {R : Finset T} {f : T → V} (h : Fits R f) {a : T → X}
    {v : V} (hv : carry R f a v ≠ 1) : ∃ t ∈ R, f t = v ∧ a t ≠ 1 := by
  have he : v ∈ f '' (R : Set T) := by
    by_contra hn
    exact hv (by simp [carry, hn])
  obtain ⟨t, ht, rfl⟩ := he
  exact ⟨t, ht, rfl, by rwa [carry_eq h a ht] at hv⟩

private theorem carry_shift {R : Finset T} {f : T → V} (h : Fits R f)
    {q t : T} (hq : q ∈ R) (ht : t ∈ R) {a : T → X}
    (ha : ∀ s, a s ≠ 1 → s ∈ R ∧ q * s ∈ R) :
    carry R f a ((f q)⁻¹ * f t) = a (q⁻¹ * t) := by
  by_cases hn : a (q⁻¹ * t) = 1
  · rw [hn]
    by_contra hx
    obtain ⟨s, hs, he, hs'⟩ := carry_ne h hx
    have hqs := (ha s hs').2
    have eq : q * s = t := h.1 hqs ht (by rw [h.2 _ hq _ hs hqs, he, mul_inv_cancel_left])
    exact hs' (by simpa only [← eq, inv_mul_cancel_left] using hn)
  · obtain ⟨hs, hp⟩ := ha _ hn
    have he : f (q⁻¹ * t) = (f q)⁻¹ * f t := by
      rw [eq_inv_mul_iff_mul_eq, ← h.2 _ hq _ hs hp, mul_inv_cancel_left]
    rw [← he, carry_eq h a hs]

/-- A finite table in the restricted wreath product can be transported by transferring a
finite piece of the top. The target may use the unrestricted base. -/
theorem transfer (s : Finset ↥(RestrictedWreath X T)) :
    ∃ R : Finset T, ∀ (V : Type u) [Group V] (f : T → V), Fits R f →
      ∃ F : ↥(RestrictedWreath X T) → X ≀ᵣ V, Fits s F := by
  let L : Set T := ⋃ w ∈ (s : Set ↥(RestrictedWreath X T)), {t | w.val.left t ≠ 1}
  let P : Set T := (fun w : ↥(RestrictedWreath X T) => w.val.right) '' (s : Set _)
  have hL : L.Finite := s.finite_toSet.biUnion (fun w _ => mem_restrictedWreath.mp w.property)
  have hP : P.Finite := s.finite_toSet.image _
  let hR := (hP.union hL).union (hP.mul hL)
  let R := hR.toFinset
  have hr {w : ↥(RestrictedWreath X T)} (hw : w ∈ s) : w.val.right ∈ R :=
    hR.mem_toFinset.mpr (Or.inl (Or.inl ⟨w, hw, rfl⟩))
  have hl {w : ↥(RestrictedWreath X T)} (hw : w ∈ s) (t : T) (ne : w.val.left t ≠ 1) :
      t ∈ L := Set.mem_iUnion₂.mpr ⟨w, hw, ne⟩
  have hs {w : ↥(RestrictedWreath X T)} (hw : w ∈ s) (t : T) (ne : w.val.left t ≠ 1) :
      t ∈ R := hR.mem_toFinset.mpr (Or.inl (Or.inr (hl hw t ne)))
  have hp {w y : ↥(RestrictedWreath X T)} (hw : w ∈ s) (hy : y ∈ s)
      (t : T) (ne : y.val.left t ≠ 1) : w.val.right * t ∈ R :=
    hR.mem_toFinset.mpr (Or.inr ⟨_, ⟨w, hw, rfl⟩, _, hl hy t ne, rfl⟩)
  refine ⟨R, ?_⟩
  intro V _ f hf
  let F := fun w : ↥(RestrictedWreath X T) =>
    (⟨carry R f w.val.left, f w.val.right⟩ : X ≀ᵣ V)
  refine ⟨F, ?_, ?_⟩
  · intro a ha b hb e
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext t
      by_cases ht : t ∈ R
      · have he := congrArg (fun z : X ≀ᵣ V => z.left (f t)) e
        change carry R f a.val.left (f t) = carry R f b.val.left (f t) at he
        rwa [carry_eq hf _ ht, carry_eq hf _ ht] at he
      · exact (not_ne_iff.mp (fun h => ht (hs ha t h))).trans
          (not_ne_iff.mp (fun h => ht (hs hb t h))).symm
    · exact hf.1 (hr ha) (hr hb) (congrArg RegularWreathProduct.right e)
  · intro a ha b hb hab
    apply RegularWreathProduct.ext
    · funext v
      change carry R f (a * b).val.left v =
        carry R f a.val.left v * carry R f b.val.left ((f a.val.right)⁻¹ * v)
      by_cases hv : v ∈ f '' (R : Set T)
      · obtain ⟨t, ht, rfl⟩ := hv
        rw [carry_eq hf _ ht, carry_eq hf _ ht,
          carry_shift hf (hr ha) ht (fun s h => ⟨hs hb s h, hp ha hb s h⟩)]
        rfl
      · have hzero : carry R f b.val.left ((f a.val.right)⁻¹ * v) = 1 := by
          by_contra hn
          obtain ⟨t, ht, he, hne⟩ := carry_ne hf hn
          exact hv ⟨a.val.right * t, hp ha hb t hne, by
            rw [hf.2 _ (hr ha) _ ht (hp ha hb t hne), he, mul_inv_cancel_left]⟩
        rw [hzero]
        simp [carry, hv]
    · exact hf.2 _ (hr ha) _ (hr hb) (hr hab)

end K855.RestrictedWreath
