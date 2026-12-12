import K2180.InflationGap

/-! Equivariant selection by presenting each problem in a specified
frame. Equal problems in that frame use literally the same choice. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set Topology Filter Function
open scoped Classical

variable {j p q : Perm} {f g : ℝ ≃o ℝ} {U U' V V' : Set ℝ}

def Sends (j : Perm) (U U' : Set ℝ) : Prop := ∀ x, x ∈ U ↔ j x ∈ U'
def Copies (j : Perm) (f : ℝ ≃o ℝ) (U : Set ℝ) : Prop := ∀ x ∈ U, f (j x) = j (f x)
def Aligned (j p q : Perm) : Prop := ∀ x, q x = j (p x)

theorem Sends.symm (h : Sends j U U') : Sends j.symm U' U :=
  fun x => by simpa using (h (j.symm x)).symm

theorem Copies.symm (h : Copies j f U) (k : Sends j U U') : Copies j.symm f U' := by
  intro x hx
  apply j.injective
  rw [← h _ ((k.symm x).mp hx),Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem Aligned.symm (h : Aligned j p q) : Aligned j.symm q p := by
  intro x; rw [h,Equiv.symm_apply_apply]

theorem anti_cmp (h : StrictAnti j) (x y : ℝ) :
    cmp (j x) (j y) = (cmp x y).swap := by
  rcases lt_trichotomy x y with a|a|a
  · rw [(cmp_eq_lt_iff _ _).mpr a,(cmp_eq_gt_iff _ _).mpr (h a)]; rfl
  · rw [a]; simp
  · rw [(cmp_eq_gt_iff _ _).mpr a,(cmp_eq_lt_iff _ _).mpr (h a)]; rfl

theorem Shade.transfer {x : ℝ} (hx : x ∈ U) (ho : IsOpen U) (hj : Signed j)
    (hf : Copies j f U) {c d : Ordering} (h : Shade f x c)
    (k : ∀ y z, cmp y z = c → cmp (j y) (j z) = d) : Shade f (j x) d := by
  have ht : Tendsto j.symm (𝓝 (j x)) (𝓝 x) := by
    simpa using (Signed.cont (f := j.symm) hj.inv).tendsto (j x)
  filter_upwards [ht (ho.mem_nhds hx),ht.eventually h] with y hy he
  have t := k _ _ he
  rw [← hf _ hy,Equiv.apply_symm_apply] at t
  exact t

theorem Admissible.in_left {x : ℝ} (h : Admissible f x) (ho : IsOpen U) (hx : x ∈ U)
    (c : Ordering) : ∃ t ∈ U, t < x ∧ Shade f t c := by
  obtain ⟨a,b,⟨ha,hb⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  obtain ⟨z,⟨l,r⟩,hz⟩ := h.left _ ha c
  exact ⟨z,k ⟨l,r.trans hb⟩,r,hz⟩

theorem Admissible.in_right {x : ℝ} (h : Admissible f x) (ho : IsOpen U) (hx : x ∈ U)
    (c : Ordering) : ∃ t ∈ U, x < t ∧ Shade f t c := by
  obtain ⟨a,b,⟨ha,hb⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  obtain ⟨z,⟨l,r⟩,hz⟩ := h.right _ hb c
  exact ⟨z,k ⟨ha.trans l,r⟩,l,hz⟩

theorem Admissible.transfer {x : ℝ} (h : Admissible f x) (hx : x ∈ U)
    (ho : IsOpen U) (hj : Signed j) (hf : Copies j f U) : Admissible f (j x) := by
  apply cut_of_sides
  · intro y hy c
    have o : IsOpen (U ∩ j ⁻¹' Ioi y) := ho.inter (isOpen_Ioi.preimage (Signed.cont (f := j) hj))
    rcases hj with m|m
    · obtain ⟨z,⟨u,v⟩,l,hz⟩ := h.in_left o ⟨hx,hy⟩ c
      exact ⟨j z,⟨v,m l⟩,hz.transfer u ho (.inl m) hf
        (fun _ _ h => (cmp_mono m _ _).trans h)⟩
    · obtain ⟨z,⟨u,v⟩,l,hz⟩ := h.in_right o ⟨hx,hy⟩ c.swap
      exact ⟨j z,⟨v,m l⟩,hz.transfer u ho (.inr m) hf
        (fun _ _ h => by rw [anti_cmp m,h]; cases c <;> rfl)⟩
  · intro y hy c
    have o : IsOpen (U ∩ j ⁻¹' Iio y) := ho.inter (isOpen_Iio.preimage (Signed.cont (f := j) hj))
    rcases hj with m|m
    · obtain ⟨z,⟨u,v⟩,l,hz⟩ := h.in_right o ⟨hx,hy⟩ c
      exact ⟨j z,⟨m l,v⟩,hz.transfer u ho (.inl m) hf
        (fun _ _ h => (cmp_mono m _ _).trans h)⟩
    · obtain ⟨z,⟨u,v⟩,l,hz⟩ := h.in_left o ⟨hx,hy⟩ c.swap
      exact ⟨j z,⟨m l,v⟩,hz.transfer u ho (.inr m) hf
        (fun _ _ h => by rw [anti_cmp m,h]; cases c <;> rfl)⟩

def pick {T : Type} (S : Set T) (h : S.Nonempty) := Classical.choose h

theorem picked {T : Type} (S : Set T) (h : S.Nonempty) : pick S h ∈ S :=
  Classical.choose_spec h

theorem pick_same {T : Type} {S S' : Set T} (h : S.Nonempty) (h' : S'.Nonempty)
    (e : S = S') : pick S h = pick S' h' := by subst S'; rfl

def HasCut (f : ℝ ≃o ℝ) (U : Set ℝ) := ∃ x ∈ U, Admissible f x
def feasible (f : ℝ ≃o ℝ) (U : Set ℝ) (p : Perm) :=
  {x : ℝ | p x ∈ U ∧ Admissible f (p x)}

theorem possible (h : HasCut f U) (p : Perm) : (feasible f U p).Nonempty := by
  obtain ⟨x,hx,k⟩ := h
  exact ⟨p.symm x,by simpa only [feasible,mem_setOf_eq,Equiv.apply_symm_apply] using And.intro hx k⟩

def cut (h : HasCut f U) (p : Perm) : ℝ := p (pick _ (possible h p))

theorem cut_spec (h : HasCut f U) (p : Perm) : cut h p ∈ U ∧ Admissible f (cut h p) :=
  picked _ (possible h p)

theorem cut_eq (h : HasCut f U) (h' : HasCut f U') (a : Aligned j p q)
    (m : Sends j U U') (o : IsOpen U) (o' : IsOpen U') (s : Signed j)
    (e : Copies j f U) : cut h' q = j (cut h p) := by
  have hs : feasible f U p = feasible f U' q := by
    ext x
    change p x ∈ U ∧ Admissible f (p x) ↔ q x ∈ U' ∧ Admissible f (q x)
    rw [a]
    constructor
    · rintro ⟨hx,k⟩
      exact ⟨(m _).mp hx,k.transfer hx o s e⟩
    rintro ⟨hx,k⟩
    have t := k.transfer hx o' (j := j.symm) s.inv (e.symm m)
    rw [Equiv.symm_apply_apply] at t
    exact ⟨(m _).mpr hx,t⟩
  unfold cut
  rw [a,pick_same (possible h p) (possible h' q) hs]

#print axioms cut_eq
end K2180.Inflation
