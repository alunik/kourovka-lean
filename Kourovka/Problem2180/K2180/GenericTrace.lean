import K2180.GenericOrbit

/-! Evaluated traces with signed crossing counts, including inverse uses. -/

noncomputable section
namespace K2180.Generic
open Set Topology Filter Function
open scoped Classical

variable {κ ι : Type} {C : κ → Chart} {f : Env ι} {i : ι} {x y z : ℝ} {m n : ℤ}

inductive Passage (C : κ → Chart) (f : Env ι) (i : ι) (x : ℝ) : ℝ → ℝ → ℤ → Prop where
  | refl (y : ℝ) : Passage C f i x y y 0
  | fixed (a : κ) {y : ℝ} (hy : y ∈ (C a).source) : Passage C f i x y (C a y) 0
  | vary (j : ι) (y : ℝ) : Passage C f i x y (Param.iso (f j) y)
      (if j = i ∧ y = x then 1 else 0)
  | rev {y z : ℝ} {m : ℤ} (p : Passage C f i x y z m) : Passage C f i x z y (-m)
  | join {y z u : ℝ} {m n : ℤ} (p : Passage C f i x y z m)
      (q : Passage C f i x z u n) : Passage C f i x y u (m + n)

lemma Passage.orbit (p : Passage C f i x y z m) : z ∈ Orbit C f y := by
  induction p with
  | refl y => exact orbit_self _ _ _
  | fixed a hy => exact ⟨.fixed a, ⟨mem_univ _,hy⟩,rfl⟩
  | vary j y => exact ⟨.vary j, mem_univ _, rfl⟩
  | rev _ ih => exact orbit_symm ih
  | join _ _ ih ih' => exact orbit_trans ih ih'

lemma Code.first (C : κ → Chart) (w : Code κ ι) (p : Point ι) :
    (w.run C p).1 = p.1 ∧ ((w.run C).symm p).1 = p.1 := by
  induction w generalizing p with
  | nil | fixed | vary => exact ⟨rfl,rfl⟩
  | rev w ih => exact ⟨(ih p).2,(ih p).1⟩
  | join v w ih ih' =>
    exact ⟨((ih' (v.run C p)).1).trans (ih p).1,
      ((ih ((w.run C).symm p)).2).trans (ih' p).2⟩

lemma Code.has_passage (w : Code κ ι) (i : ι) (x : ℝ) (hw : (f,y) ∈ (w.run C).source) :
    ∃ m, Passage C f i x y (w.run C (f,y)).2 m := by
  induction w generalizing y with
  | nil => exact ⟨0,.refl y⟩
  | fixed a => exact ⟨0,.fixed a hw.2⟩
  | vary j => exact ⟨_,.vary j y⟩
  | rev w ih =>
    let z := ((w.run C).symm (f,y)).2
    have he : (f,z) = (w.run C).symm (f,y) := Prod.ext (w.first C (f,y)).2.symm rfl
    have hz : (f,z) ∈ (w.run C).source := he.symm ▸ (w.run C).map_target hw
    obtain ⟨m,hm⟩ := ih hz
    have he' : w.run C (f,z) = (f,y) := by rw [he, (w.run C).right_inv hw]
    rw [he'] at hm
    exact ⟨-m,.rev hm⟩
  | join v w ih ih' =>
    let z := (v.run C (f,y)).2
    have he : (f,z) = v.run C (f,y) := Prod.ext (v.first C (f,y)).1.symm rfl
    have hz : (f,z) ∈ (w.run C).source := he.symm ▸
      (show v.run C (f,y) ∈ (w.run C).source from hw.2)
    obtain ⟨m,hm⟩ := ih hw.1
    obtain ⟨n,hn⟩ := ih' hz
    have ht : (Code.join v w).run C (f,y) = w.run C (f,z) := by rw [he]; rfl
    rw [ht]
    exact ⟨m+n,.join hm hn⟩

theorem Passage.count (p : Passage C f i x y z m) (hg : Regular C f x) :
    m = height C f i x z - height C f i x y := by
  induction p with
  | refl => simp
  | fixed a hy => rw [height_fixed a hy,sub_self]
  | vary j y => exact (height_variable hg i j y).symm
  | rev _ ih => omega
  | join _ _ ih ih' => omega

theorem Passage.closed (p : Passage C f i x y y m) (hg : Regular C f x) : m = 0 := by
  rw [p.count hg, sub_self]

theorem Passage.edge {G : Type*} [Group G] (p : Passage C f i x y z m)
    (hg : Regular C f x) (q : G) :
    q ^ m * q ^ height C f i x y = q ^ height C f i x z := by
  rw [p.count hg, ← zpow_add, sub_add_cancel]

theorem height_power {G : Type*} [Group G] (C : κ → Chart) (f : Env ι) (i : ι)
    (x y : ℝ) (q : G) : q ^ height C f i x y = if height C f i x y = 0 then 1 else q := by
  rcases height_binary C f i x y with h|h <;> simp [h]

end K2180.Generic
