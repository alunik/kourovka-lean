import K345.Chain

/-! Sequential direct limits of groups along embeddings. -/
namespace K345
noncomputable section
variable {T : ℕ → Type} [∀ i, Group (T i)] (f : ∀ i, T i →* T (i+1))

def ascend (i j : ℕ) (h : i ≤ j) : T i →* T j :=
  Nat.leRecOn (C := fun k => T i →* T k) h
    (fun {k} u => (f k).comp u) (MonoidHom.id _)

theorem ascend_step {i j : ℕ} (h : i ≤ j) (x : T i) :
    ascend f i (j+1) (Nat.le.step h) x = f j (ascend f i j h x) := by
  unfold ascend
  rw [Nat.leRecOn_succ h]
  rfl

@[simp] theorem ascend_base (i : ℕ) (x : T i) : ascend f i i le_rfl x = x := by
  unfold ascend
  rw [Nat.leRecOn_self]
  rfl

instance ascend_system : DirectedSystem T (fun i j h => ascend f i j h) where
  map_self := fun {i} => ascend_base f i
  map_map := by
    intro k j i h t x
    induction k, t using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [ascend_step f hk, ascend_step f (h.trans hk), ih]

abbrev UnionG := DirectLimit T (ascend f)

def incl (i : ℕ) : T i →* UnionG f where
  toFun x := ⟦⟨i,x⟩⟧
  map_one' := (DirectLimit.one_def (f := ascend f) i).symm
  map_mul' := fun x y => (DirectLimit.mul_def (f := ascend f) i x y).symm

theorem incl_inj (hf : ∀ i, Function.Injective (f i)) (i : ℕ) :
    Function.Injective (incl f i) := by
  apply DirectLimit.mk_injective (ascend f)
  intro a b h
  induction b, h using Nat.le_induction with
  | base => intro x y he; simpa using he
  | succ b hb ih =>
    intro x y he
    rw [ascend_step f hb, ascend_step f hb] at he
    exact ih (hf b he)

theorem incl_ascend {i j : ℕ} (h : i ≤ j) (x : T i) :
    incl f j (ascend f i j h x) = incl f i x :=
  DirectLimit.mk_apply (f := ascend f) i j x h

theorem incl_mono : Monotone (fun i => (incl f i).range) := by
  intro i j hij x hx
  obtain ⟨z,rfl⟩ := hx
  exact ⟨_, incl_ascend f hij z⟩

theorem repr_exists (x : UnionG f) : ∃ i a, incl f i a = x := by
  obtain ⟨i,a,h⟩ := DirectLimit.exists_eq_mk (ascend f) x
  exact ⟨i,a,h.symm⟩

theorem repr_two (x y : UnionG f) : ∃ i a b, incl f i a = x ∧ incl f i b = y := by
  obtain ⟨i,a,b,h,k⟩ := DirectLimit.exists_eq_mk₂ (ascend f) x y
  exact ⟨i,a,b,h.symm,k.symm⟩

end
end K345
