import K516.DoubleDef

/-! A walk without immediate returns, started at the terminal vertex on
the source side, can only run backwards through the machine. -/
namespace K516.Double

private def locked (P : Progressions) (s : Bool) (x : ℤ) (prev : Option (I P)) : Prop :=
  (s = false ∧ prev = none ∧ x = P.τ) ∨
  (s = false ∧ ∃ i k, prev = some (some i) ∧ x = (P.rule i).src k) ∨
  (s = true ∧ prev = some none)

private theorem lock_step (P : Progressions) {s : Bool} {x y : ℤ}
    {prev : Option (I P)} {i : I P}
    (hl : locked P s x prev) (he : edge P i s x y) (hne : prev ≠ some i) :
    locked P (!s) y (some i) := by
  obtain ⟨k,hx,hy⟩ := he
  rcases hl with ⟨rfl,rfl,rfl⟩ | ⟨rfl,j,l,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases i with
    | none => exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    | some i => exact (P.terminal i k hx.symm).elim
  · cases i with
    | none => exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    | some i =>
      have eq := P.disjoint j i l k hx
      exact (hne (by rw [eq])).elim
  · cases i with
    | none => exact (hne rfl).elim
    | some i => exact Or.inr (Or.inl ⟨rfl,i,k,rfl,hy⟩)

private theorem locked_walk (P : Progressions) {s : Bool} {x z : ℤ}
    {prev : Option (I P)} {n : ℕ} (h : Walk P s x prev z n)
    (hl : locked P s x prev) (hz : z = P.τ) : n = 0 ∧ prev = none := by
  induction h with
  | nil =>
    refine ⟨rfl, ?_⟩
    rcases hl with ⟨_,he,_⟩ | ⟨_,i,k,_,h⟩ | ⟨he,_⟩
    · exact he
    · exact (P.terminal i k (h.symm.trans hz)).elim
    · cases he
  | cons he hne _ ih =>
    have hp := (ih (lock_step P hl he hne) hz).2
    cases hp

theorem walk_empty (P : Progressions) {n : ℕ} (h : Walk P false P.τ none P.τ n) :
    n = 0 :=
  (locked_walk P h (Or.inl ⟨rfl,rfl,rfl⟩) rfl).1

end K516.Double
