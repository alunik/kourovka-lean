import K2180.RecursionTerminal

/-!
# Reading an arbitrary supported global map at a fixed terminal

No hypothesis says in advance that the map respects each selected site.
This follows from connectedness of the segment between a point and its
image and disjointness of the open sites.
-/
namespace K2180.Recursion.Access
open Set
noncomputable section

variable {ι : Type*} {I O Y : ι → Chart} {F : Line}

theorem keeps (hy : Separated Y) (hf : ∀ x, ¬ Hit Y x → F x = x)
    (i : ι) {x : ℝ} (hx : x ∈ range (Y i)) : F x ∈ range (Y i) := by
  let V := ⋃ j : {j : ι // i ≠ j}, range (Y j.val)
  have hv : IsOpen V := isOpen_iUnion (fun j => (Y j.val).open_range)
  have hd : Disjoint (range (Y i)) V := by
    apply Set.disjoint_left.mpr
    rintro z ⟨y,rfl⟩ hz
    obtain ⟨j,t,ht⟩ := mem_iUnion.mp hz
    exact j.property (hy ht.symm)
  have inc : uIcc x (F x) ⊆ range (Y i) ∪ V := by
    intro y hy'
    have hh : Hit Y y := by
      by_contra hn
      have he := hf y hn
      have ne : x ≠ y := fun e => hn ⟨i,e ▸ hx⟩
      rcases mem_uIcc.mp hy' with h|h
      · exact h.2.not_gt (by simpa only [he] using F.strictMono (lt_of_le_of_ne h.1 ne))
      · exact h.1.not_gt (by simpa only [he] using F.strictMono (lt_of_le_of_ne h.2 ne.symm))
    obtain ⟨j,t,rfl⟩ := hh
    by_cases e : i = j
    · subst j
      exact Or.inl ⟨t,rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,t,rfl⟩)
  exact isPreconnected_uIcc.subset_left_of_subset_union (Y i).open_range hv hd inc
    ⟨x,left_mem_uIcc,hx⟩ right_mem_uIcc

theorem supported_paste (hy : Separated Y) (hf : ∀ x, ¬ Hit Y x → F x = x) :
    ∃ m : ι → Line, paste hy m = F := by
  have hinv (x : ℝ) (hx : ¬ Hit Y x) : F.symm x = x := by
    apply F.injective
    rw [OrderIso.apply_symm_apply,hf x hx]
  have exists_m (i : ι) : ∃ m : Line, ∀ x, Y i (m x) = F (Y i x) := by
    choose f he using fun x : ℝ => keeps hy hf i (mem_range_self x)
    have mono : StrictMono f := by
      intro x y h
      rcases (Y i).sign with hi|hi
      · apply hi.lt_iff_lt.mp
        rw [he,he]
        exact F.strictMono (hi h)
      apply hi.lt_iff_gt.mp
      rw [he,he]
      exact F.strictMono (hi h)
    have onto : Function.Surjective f := by
      intro y
      obtain ⟨x,hx⟩ := keeps hy hinv i (mem_range_self y)
      refine ⟨x,(Y i).inj ?_⟩
      rw [he,hx,OrderIso.apply_symm_apply]
    exact ⟨StrictMono.orderIsoOfSurjective f mono onto,he⟩
  choose m hm using exists_m
  refine ⟨m,?_⟩
  ext x
  by_cases h : Hit Y x
  · obtain ⟨i,t,rfl⟩ := h
    rw [paste_on,hm]
  rw [paste_off hy _ h,hf _ h]

variable {α β : ι → Type*} {d : ℕ}

/-- Only the values stored in the terminal depend on the supported
map. The four words can be fixed before the map is known. -/
theorem supported_word (hi : Separated I) (ho : Separated O) (hy : Separated Y)
    (hf : ∀ x, ¬ Hit Y x → F x = x)
    (j : ∀ i, β i) (S : ι → Line) (b : ι → Chart)
    (hs : ∀ i, Separated (layer (S i) (b i))) (w u v c : Word d) :
    ∃ p : ι → Line, ∀ (A : ∀ i, Record (α i) (β i)) (s : History.Tuple d),
      (∀ i, (A i).Good) → (∀ i, (A i).p (j i) = p i) →
      Reads (eval s w) I O (fun i => (A i).q) →
      eval s u = paste (terminal_sep hi A j) S →
      eval s v = paste (terminal_sep ho A j) S →
      (∀ i x, eval s c (Y i x) = terminalChart O A j i (b i x)) →
      eval s (repair w u v c) = F := by
  obtain ⟨m,hm⟩ := supported_paste hy hf
  refine ⟨fun i => program (hs i) (m i),?_⟩
  intro A s h hp hw hu hv hc
  rw [eval_repair,hu,hv,← hm]
  exact fixed_extract hi ho hy j S b hs m h hw hp hc

#print axioms supported_paste
#print axioms supported_word
end
end K2180.Recursion.Access
