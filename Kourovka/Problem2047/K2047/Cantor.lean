import K2047.Base

/-!
We code the line alphabet by four bits. A nonempty clopen subset of the
resulting binary shift is again Cantor space by finite prefix subdivision.
-/
noncomputable section
open Set Topology Function
namespace K2047

lemma prep_cont (b : Bool) : Continuous (prep b) := by
  apply continuous_pi
  intro n
  cases n
  · exact continuous_const
  · exact continuous_apply _

lemma prep_inj (b : Bool) : Injective (prep b) := by
  intro x y h
  funext n
  exact congrFun h (n+1)

lemma prep_head (x : Bits) : prep (x 0) (fun i => x (i+1)) = x := by
  funext n
  cases n <;> rfl

private lemma prep_sep (x y : Bits) : prep false x ≠ prep true y := by
  intro h
  exact Bool.false_ne_true (congrFun h 0)

private def splitBits : (Bits ⊕ Bits) ≃ₜ Bits := by
  have inj := (prep_inj false).sumElim (prep_inj true) prep_sep
  have surj : Surjective (Sum.elim (prep false) (prep true)) := by
    intro x
    have e := prep_head x
    cases hx : x 0
    · exact ⟨.inl (fun i => x (i+1)), hx ▸ e⟩
    · exact ⟨.inr (fun i => x (i+1)), hx ▸ e⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨inj,surj⟩)
    ((prep_cont false).sumElim (prep_cont true))

def codeX : X ≃ₜ Bits := by
  let e : Symbol ≃ (Fin 4 → Bool) := Fintype.equivOfCardEq (by
    simp [Symbol, A])
  let h₁ : Line ≃ₜ (ℤ → Fin 4 → Bool) :=
    Homeomorph.piCongrRight fun _ => e.toHomeomorphOfDiscrete
  let h₂ : (ℤ → Fin 4 → Bool) ≃ₜ (ℤ × Fin 4 → Bool) :=
    Continuous.homeoOfEquivCompactToT2 (f := (Equiv.curry ℤ (Fin 4) Bool).symm) (by
      apply continuous_pi
      intro i
      exact (continuous_apply i.2).comp (continuous_apply i.1))
  let h₃ : (ℤ × Fin 4 → Bool) ≃ₜ Bits :=
    Homeomorph.piCongrLeft (Y := fun _ : ℕ => Bool)
      (Classical.choice (inferInstance : Nonempty ((ℤ × Fin 4) ≃ ℕ)))
  exact ((h₁.trans (h₂.trans h₃)).sumCongr (Homeomorph.refl Bits)).trans splitBits

lemma open_cyl {s : Set Bits} (hs : IsOpen s) {x : Bits} (hx : x ∈ s) :
    ∃ n, PiNat.cylinder x n ⊆ s := by
  obtain ⟨_, ⟨y,n,rfl⟩, hxy, sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hs
  rw [← PiNat.mem_cylinder_iff_eq.mp hxy] at sub
  exact ⟨n, sub⟩

private lemma prefix_bound {s : Set Bits} (hs : IsClopen s) :
    ∃ n : ℕ, ∀ x ∈ s, ∀ y : Bits, (∀ i < n, y i = x i) → y ∈ s := by
  classical
  choose n hn using fun x : s => open_cyl hs.2 x.2
  obtain ⟨t, ht⟩ := hs.1.isCompact.elim_finite_subcover (fun x : s => PiNat.cylinder x.val (n x))
    (fun x => PiNat.isOpen_cylinder _ _ _) (fun x hx => mem_iUnion.mpr
      ⟨⟨x,hx⟩, PiNat.self_mem_cylinder x _⟩)
  refine ⟨t.sup n, ?_⟩
  intro x hx y hy
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (ht hx)
  apply hn z
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  exact (hy i (hi.trans_le (Finset.le_sup hz))).trans (PiNat.mem_cylinder_iff.mp hxz i hi)

private def Piece (s : Set Bits) : Prop :=
  s = ∅ ∨ ∃ f : Bits → Bits, Continuous f ∧ Injective f ∧ range f = s

private lemma piece_push {s : Set Bits} (h : Piece s) (b : Bool) : Piece (prep b '' s) := by
  rcases h with rfl | ⟨f,hf,hfi,rfl⟩
  · exact Or.inl (image_empty _)
  exact Or.inr ⟨prep b ∘ f, (prep_cont b).comp hf, (prep_inj b).comp hfi, range_comp _ _⟩

private lemma piece_union {s t : Set Bits} (hs : Piece s) (ht : Piece t)
    (h : Disjoint s t) : Piece (s ∪ t) := by
  rcases hs with rfl | ⟨f,hf,hfi,rfl⟩
  · simpa using ht
  rcases ht with rfl | ⟨g,hg,hgi,rfl⟩
  · rw [union_empty]
    exact Or.inr ⟨_,hf,hfi,rfl⟩
  have hd : ∀ x y, f x ≠ g y := by
    intro x y hh
    exact disjoint_left.mp h (mem_range_self x) ⟨y,hh.symm⟩
  refine Or.inr ⟨Sum.elim f g ∘ splitBits.symm, (hf.sumElim hg).comp splitBits.symm.continuous,
    (hfi.sumElim hgi hd).comp splitBits.symm.injective, ?_⟩
  rw [range_comp, splitBits.symm.surjective.range_eq, image_univ]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    cases x with
    | inl x => exact Or.inl (mem_range_self _)
    | inr y => exact Or.inr (mem_range_self _)
  · rintro (⟨x,rfl⟩ | ⟨y,rfl⟩)
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr y, rfl⟩

private lemma piece_of_prefix (n : ℕ) (s : Set Bits)
    (h : ∀ x ∈ s, ∀ y : Bits, (∀ i < n, y i = x i) → y ∈ s) : Piece s := by
  induction n generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with hs | ⟨x,hx⟩
    · exact Or.inl hs
    have he : s = univ := eq_univ_of_forall fun y => h x hx y (by simp)
    exact Or.inr ⟨id,continuous_id,injective_id,range_id.trans he.symm⟩
  | succ n ih =>
    have part (b : Bool) : Piece (prep b '' (prep b ⁻¹' s)) := by
      apply piece_push
      apply ih
      intro x hx y he
      apply h (prep b x) hx (prep b y)
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact he i (Nat.lt_of_succ_lt_succ hi)
    have hu : prep false '' (prep false ⁻¹' s) ∪ prep true '' (prep true ⁻¹' s) = s := by
      refine Subset.antisymm (union_subset (image_preimage_subset _ _) (image_preimage_subset _ _)) ?_
      intro x hx
      have hp : x ∈ prep (x 0) '' (prep (x 0) ⁻¹' s) :=
        ⟨fun i => x (i+1), by simpa only [mem_preimage, prep_head] using hx, prep_head x⟩
      cases he : x 0 <;> rw [he] at hp
      · exact Or.inl hp
      · exact Or.inr hp
    rw [← hu]
    apply piece_union (part false) (part true)
    rw [disjoint_left]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    exact prep_sep x y he.symm

private lemma cantoric (s : Set X) (hs : IsClopen s) (hn : s.Nonempty) :
    Nonempty (Bits ≃ₜ s) := by
  let t := codeX.symm ⁻¹' s
  have ht : IsClopen t := hs.preimage codeX.symm.continuous
  obtain ⟨n, hh⟩ := prefix_bound ht
  rcases piece_of_prefix n t hh with hem | ⟨f, hf, hi, hr⟩
  · exact absurd hem (hn.preimage codeX.symm.surjective).ne_empty
  let h₁ : Bits ≃ₜ range f := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hi)
    (hf.subtype_mk _)
  let h₂ : t ≃ₜ s := codeX.symm.subtype (fun _ => Iff.rfl)
  exact ⟨h₁.trans ((Homeomorph.setCongr hr).trans h₂)⟩

theorem iso (s t : Set X) (hs : IsClopen s) (hn : s.Nonempty)
    (ht : IsClopen t) (hm : t.Nonempty) : Nonempty (s ≃ₜ t) := by
  obtain ⟨e⟩ := cantoric s hs hn
  obtain ⟨f⟩ := cantoric t ht hm
  exact ⟨e.symm.trans f⟩

end K2047
