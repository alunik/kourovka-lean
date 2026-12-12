import Kohl.EncodeRows
import Kohl.EncodeCopies

/-! A matching of two rows gives a single normalized class transposition. -/
namespace Kohl.Encoding

private theorem row_injective (c : Bool) (a : Row) :
    Function.Injective (fun i => pack c (a.atIndex i)) := by
  intro i j h
  have hh := congrArg project h
  simp only [project_pack] at hh
  have he : a.m * i + a.r = a.m * j + a.r := congrArg Prod.snd hh
  have hp := a.nonneg.trans_lt a.small
  exact mul_left_cancel₀ hp.ne' (add_right_cancel he)

private def residue (c : Bool) (a : Row) : ℤ := 14 * a.r + offset c a.tag

private theorem row_bounds (c : Bool) (a : Row) :
    0 ≤ residue c a ∧ residue c a < 14 * a.m := by
  have := offset_bounds c a.tag
  have h1 := a.nonneg
  have h2 := a.small
  unfold residue
  omega

private theorem row_equation (c : Bool) (a : Row) (i : ℤ) :
    14 * a.m * i + residue c a = pack c (a.atIndex i) := by
  simp only [pack, Row.atIndex, residue]
  ring

/-- A generator either exchanges the copies of one state or realizes a row
of edges. Requiring a complete row keeps the generators finite in number. -/
def Allowed (a b : Row) : Prop :=
  (∃ t : Tag, a = whole t ∧ b = whole t) ∨
  (∀ i, Edge (a.atIndex i) (b.atIndex i))

private theorem paired {a b : Row} (h : Allowed a b) (i : ℤ) :
    Conn (a.atIndex i) (b.atIndex i) := by
  rcases h with ⟨t,rfl,rfl⟩ | h
  · exact .refl _
  · exact .rel _ _ (h i)

theorem perm_of_pair {a b : Row} (h : Allowed a b) :
    ∃ g : Equiv.Perm ℤ, IsCT g ∧
      (∀ i, g (pack false (a.atIndex i)) = pack true (b.atIndex i)) ∧
      ∀ x, Conn (project x) (project (g x)) := by
  obtain ⟨g,gf,gb,go⟩ := swap_images _ _ (row_injective false a) (row_injective true b)
    (fun _ _ => disjoint_copies _ _)
  refine ⟨g, ?_, gf, ?_⟩
  · have ha := row_bounds false a
    have hb := row_bounds true b
    refine ⟨14 * a.m, 14 * b.m, residue false a, residue true b, ha.1, ha.2, hb.1, hb.2,
      ?_, ?_, ?_, ?_⟩
    · intro i j
      rw [row_equation, row_equation]
      exact disjoint_copies _ _
    · intro i
      rw [row_equation, row_equation]
      exact gf i
    · intro i
      rw [row_equation, row_equation]
      exact gb i
    · intro x hx hy
      apply go
      · intro i
        rw [← row_equation]
        exact hx i
      · intro i
        rw [← row_equation]
        exact hy i
  · intro x
    by_cases hx : ∃ i, x = pack false (a.atIndex i)
    · obtain ⟨i,rfl⟩ := hx
      rw [gf, project_pack, project_pack]
      exact paired h i
    by_cases hy : ∃ i, x = pack true (b.atIndex i)
    · obtain ⟨i,rfl⟩ := hy
      rw [gb, project_pack, project_pack]
      exact .symm _ _ (paired h i)
    rw [go x (fun i he => hx ⟨i,he⟩) (fun i he => hy ⟨i,he⟩)]
    exact .refl _

end Kohl.Encoding
