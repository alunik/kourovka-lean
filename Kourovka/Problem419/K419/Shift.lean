import K419.Support

/-! Moving one extra copy of a row group into the restricted direct product. -/
namespace K419
noncomputable section
open scoped Classical
variable {Q : Type*} [Group Q] (M : Rows Q)

private def step (i : Rows Q × ℕ) : Rows Q × ℕ :=
  (i.1, if i.1 = M then i.2 + 1 else i.2)

private theorem step_inj : Function.Injective (step M) := by
  rintro ⟨A,n⟩ ⟨B,m⟩ h
  have he : A = B := congrArg Prod.fst h
  subst B
  by_cases e : A = M <;> simpa [step, e] using h

private theorem splitIndex (i : Rows Q × ℕ) :
    i = (M, 0) ∨ ∃ j, i = step M j := by
  rcases i with ⟨A,n⟩
  by_cases h : A = M
  · subst A
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨(M,n), by simp [step]⟩
  · exact Or.inr ⟨(A,n), by simp [step,h]⟩

private def put (x : M.val × supportGroup Q) (i : Rows Q × ℕ) : Q :=
  if i.1 = M then
    match i.2 with
    | 0 => x.1.val
    | n+1 => x.2.val (M,n)
  else x.2.val i

private theorem put_head (x : M.val × supportGroup Q) : put M x (M,0) = x.1.val := by
  simp [put]

private theorem put_step (x : M.val × supportGroup Q) (i : Rows Q × ℕ) :
    put M x (step M i) = x.2.val i := by
  rcases i with ⟨A,n⟩
  by_cases e : A = M <;> simp [step, put, e]

private def push (x : M.val × supportGroup Q) : supportGroup Q := by
  refine ⟨put M x, ?_, ?_⟩
  · intro i
    rcases splitIndex M i with rfl | ⟨j, rfl⟩
    · rw [put_head]; exact x.1.property
    · rw [put_step]; exact x.2.property.1 j
  · apply ((x.2.property.2.image (step M)).insert (M,0)).subset
    intro i hi
    rcases splitIndex M i with rfl | ⟨j, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨j, fun he => hi ((put_step M x j).trans he), rfl⟩

private def pop (r : supportGroup Q) : M.val × supportGroup Q :=
  (⟨r.val (M,0), r.property.1 (M,0)⟩,
    ⟨fun i => r.val (step M i), fun i => r.property.1 (step M i),
      r.property.2.preimage (step_inj M).injOn⟩)

/-- A noncommutative coordinate reindexing, with the added element in slot zero. -/
def absorb : M.val × supportGroup Q ≃* supportGroup Q where
  toFun := push M
  invFun := pop M
  left_inv x := Prod.ext (Subtype.ext (put_head M x)) (Subtype.ext (funext (put_step M x)))
  right_inv r := by
    apply Subtype.ext
    funext i
    change put M (pop M r) i = r.val i
    rcases splitIndex M i with rfl | ⟨j, rfl⟩
    · exact put_head M _
    · exact put_step M _ _
  map_mul' x y := by
    apply Subtype.ext
    funext i
    change put M (x * y) i = put M x i * put M y i
    rcases splitIndex M i with rfl | ⟨j, rfl⟩
    · rw [put_head, put_head, put_head]; rfl
    · rw [put_step, put_step, put_step]; rfl

end
end K419
