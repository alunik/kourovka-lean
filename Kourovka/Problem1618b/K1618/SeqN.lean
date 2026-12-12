import K1618.Seq

/-! One-sided sequences form the next stage of the tower. -/
noncomputable section
namespace K1618.Seq
variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
  {S : Stage Q A} {D : Step S B}

private def eraseHead (a : Seq D ℕ) : Seq D ℕ :=
  ⟨Finsupp.comapDomain Nat.succ a.val (fun _ _ _ _ h => Nat.succ.inj h)⟩

private theorem eraseHead_apply (a : Seq D ℕ) (i : ℕ) :
    (eraseHead a).val i = a.val (i+1) := rfl

private theorem tail_eraseHead (a : Seq D ℕ) (j : ℕ) :
    tail D j (eraseHead a) = tail D (j+1) a := by
  apply S.coord.injective
  ext n
  rw [tail_apply, tail_apply, eraseHead_apply]
  simp only [Nat.cast_id]
  congr 2
  omega

def drop (D : Step S B) : Seq D ℕ →* Seq D ℕ where
  toFun := eraseHead
  map_one' := by ext; rfl
  map_mul' a b := by
    ext i
    simp only [eraseHead_apply, mul_apply, tail_eraseHead]

private def insertZero (a : Seq D ℕ) : Seq D ℕ :=
  ⟨Finsupp.embDomain ⟨Nat.succ, Nat.succ_injective⟩ a.val⟩

private theorem insertZero_zero (a : Seq D ℕ) :
    (insertZero a).val 0 = 0 :=
  Finsupp.embDomain_of_notMem_range ⟨Nat.succ, Nat.succ_injective⟩ a.val 0
    (by rintro ⟨n, h⟩; exact Nat.succ_ne_zero _ h)

private theorem insertZero_succ (a : Seq D ℕ) (i : ℕ) :
    (insertZero a).val (i+1) = a.val i :=
  Finsupp.embDomain_apply_self ⟨Nat.succ, Nat.succ_injective⟩ a.val i

private theorem tail_insertZero (a : Seq D ℕ) (j : ℕ) :
    tail D (j+1) (insertZero a) = tail D j a := by
  apply S.coord.injective
  ext n
  simp only [tail_apply, Nat.cast_id, Nat.succ_add, insertZero_succ]

def up (D : Step S B) : Seq D ℕ →* Seq D ℕ where
  toFun := insertZero
  map_one' := by
    ext i
    cases i with
    | zero => exact insertZero_zero _
    | succ i => exact insertZero_succ _ i
  map_mul' a b := by
    ext i
    cases i with
    | zero => simp only [mul_apply, insertZero_zero, map_zero, add_zero]
    | succ i =>
      rw [insertZero_succ, mul_apply, mul_apply, insertZero_succ, insertZero_succ, tail_insertZero]

def stage (D : Step S B) : Stage (Seq D ℕ) B where
  coord := equiv D ℕ
  drop := drop D
  up := up D
  act := fun a => D.act (tail D (0 : ℕ) a)
  act_one := by intro b; rw [map_one, D.act_one]
  act_mul := by intro a b c; rw [map_mul, D.act_mul]
  seed := D.v
  coord_one := rfl
  drop_apply := eraseHead_apply
  up_zero := insertZero_zero
  up_succ := insertZero_succ
  mul_zero := by
    intro a b
    change (a*b).val 0 = a.val 0 + D.act (tail D 0 (eraseHead a)) (b.val 0)
    rw [mul_apply, tail_eraseHead]

@[simp] theorem stage_coord (a : Seq D ℕ) : (stage D).coord a = a.val := rfl

@[simp] theorem stage_seed (D : Step S B) : (stage D).seed = D.v := rfl

theorem stage_act (a : Seq D ℕ) : (stage D).act a = D.act (tail D 0 a) := rfl

@[simp] theorem tail_up (a : Seq D ℕ) :
    tail D 0 ((stage D).up a) = S.up (tail D 0 a) := by
  apply S.coord.injective
  ext i
  change S.coord (tail D 0 (insertZero a)) i = _
  cases i with
  | zero => simp [S.up_zero, insertZero_zero]
  | succ i => simp [S.up_succ, insertZero_succ]

@[simp] theorem tail_drop (a : Seq D ℕ) :
    tail D 0 ((stage D).drop a) = S.drop (tail D 0 a) :=
  (tail_eraseHead a 0).trans (drop_tail 0 a).symm

@[simp] theorem tail_letter (D : Step S B) (i : ℕ) :
    tail D (0 : ℕ) ((stage D).letter i) = S.letter i := by
  apply S.coord.injective
  ext j
  change S.coord (tail D 0 (single D i D.v)) j = _
  by_cases h : i = j
  · subst j
    simp [Stage.letter, D.fv]
  · simp [Stage.letter, h]

theorem tail_map_closure (D : Step S B) (hg : S.Generates) :
    Subgroup.map (tail D (0 : ℕ)) (Subgroup.closure (Set.range (stage D).letter)) = ⊤ := by
  apply top_unique
  rw [← show Subgroup.closure (Set.range S.letter) = ⊤ from hg]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨(stage D).letter i, Subgroup.subset_closure ⟨i, rfl⟩, tail_letter D i⟩

theorem tail_surjective (D : Step S B) (hg : S.Generates) :
    Function.Surjective (tail D (0 : ℕ)) := by
  intro q
  have h : q ∈ Subgroup.map (tail D (0 : ℕ)) (Subgroup.closure (Set.range (stage D).letter)) :=
    (tail_map_closure D hg).symm ▸ (Subgroup.mem_top q)
  obtain ⟨a, _, e⟩ := h
  exact ⟨a, e⟩

end K1618.Seq
