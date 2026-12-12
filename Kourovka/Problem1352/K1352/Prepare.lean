import K1352.Tree
import K1352.SumSupport
import K1352.SCLaw

/-! From a joint law to the group on the free algebra and a point in one
summand. All statements allow an empty family of summands. -/
namespace K1352

variable {I X : Type} {T : I → Theory}

private theorem prep_ne_zero (F : Forest T X) : ¬ JointLaw T 0 := by
  rintro ⟨t, ht⟩
  have h := ht X F.m
  have e : F.v 0 = F.v 1 :=
    ((h.kill (F.v 1) (F.v 0)).symm.trans (h.comm _ _)).trans (h.kill (F.v 0) (F.v 1))
  exact Nat.zero_ne_one (F.vinj e)

/-- Individually nontrivial disjoint presentations have a common
nontrivial model, so their joint group law cannot have exponent one. -/
theorem noncollapse : Noncollapse := by
  intro I T h
  obtain ⟨X, ⟨F⟩⟩ := exists_forest T h
  exact prep_ne_zero F

theorem prep_group (F : Forest T X) (d : ℕ) (h : JointLaw T d) :
    ∃ _ : AddCommGroup X,
      (∀ f : X → X, Endo F.m f → ∀ x y, f (x + y) = f x + f y) ∧
      (∀ x : X, (d+1) • x = 0) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (fun e => prep_ne_zero F (e ▸ h))
  obtain ⟨t, ht⟩ := h
  let G := (ht X F.m).asGroup hd (F.v 0)
  refine ⟨G, bin_pres F.m t, ?_⟩
  intro x
  rw [← sc_pow_add]
  exact (ht X F.m).power_eq x (F.v 0)

private theorem prep_leaf (F : Forest T X) (x : X) (hx : F.ground x) :
    ∃ (i : I) (w : X), F.root w = some i ∧ ∀ y, y ∉ F.kids w := by
  induction x using (measure F.ht).wf.induction with
  | h x ih =>
    cases hr : F.root x with
    | none =>
      obtain ⟨n,rfl⟩ := F.isVar x hr
      exact ((F.var_support n ∅).mp hx).elim
    | some i =>
      by_cases h : ∃ y, y ∈ F.kids x
      · obtain ⟨y,hy⟩ := h
        exact ih y (F.lower hy) (F.kid_support hx hy)
      · exact ⟨i,x,hr,fun y hy => h ⟨y,hy⟩⟩

/-- The value at a ground vertex with no children is determined by its
own colour alone. Varying the dummy argument at all alien names is harmless. -/
theorem prep_point (F : Forest T X) [AddCommGroup X]
    (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y) :
    ∃ i : I, ∃ p : ∀ {Y : Type}, Model (T i) Y → Y → Y,
      ∀ {Y Z : Type} (B : Model (T i) Y) (C : Model (T i) Z) (f : Y → Z),
        Pres B C f → ∀ y z, f (p B y) = p C z := by
  have zero (f : X → X) (hf : Endo F.m f) : f 0 = 0 := by
    apply add_left_cancel (a := f 0)
    rw [← hadd f hf, zero_add, add_zero]
  have h : F.ground (0 : X) := fun f g hf hg _ => (zero f hf).trans (zero g hg).symm
  obtain ⟨i,w,hw,hk⟩ := prep_leaf F 0 h
  refine ⟨i, fun B y => F.lift i B (fun _ => y) w, ?_⟩
  intro Y Z B C f hf y z
  exact F.det hw (hf.comp (F.lift_pres i B (fun _ => y)))
    (F.lift_pres i C (fun _ => z)) (fun u hu => (hk u hu).elim)

end K1352
