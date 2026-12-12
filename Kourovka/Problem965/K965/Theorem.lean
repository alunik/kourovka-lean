import K965.Stages
import K965.Moves
import K965.Pair
import K965.Solvable

/-! Sysak's question. All three groups live in permutations of the same set of words. -/
namespace K965

def two (x : P) (h : x*x = 1) : Subgroup P where
  carrier := {1,x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro u v hu hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [h]
  inv_mem' := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right h)

instance (x : P) (h : x*x = 1) : Finite (two x h) :=
  (Set.finite_singleton x |>.insert (1 : P)).to_subtype

theorem two_le {x : P} {h : x*x = 1} {H : Subgroup P} (hx : x ∈ H) : two x h ≤ H := by
  intro g hg
  change g ∈ ({1,x} : Set P) at hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact H.one_mem
  · exact hx

def D := Subgroup.closure ({a,b} : Set P)
theorem a_mem : a ∈ D := Subgroup.subset_closure (by simp)
theorem b_mem : b ∈ D := Subgroup.subset_closure (by simp)
theorem left_le : two a a_sq ≤ D := two_le a_mem
theorem right_le : two b b_sq ≤ D := two_le b_mem
theorem left_inc : two a a_sq ≤ up (two a a_sq) := two_le a_step
theorem right_inc : two b b_sq ≤ up (two b b_sq) := two_le b_step

theorem D_inc : D ≤ up D := by
  apply (Subgroup.closure_le _).mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact up_mono left_le a_step
  · exact up_mono right_le b_step

def whole := tower D D_inc
def left := tower (two a a_sq) left_inc
def right := tower (two b b_sq) right_inc

theorem left_sub : left ≤ whole := tower_le left_le
theorem right_sub : right ≤ whole := tower_le right_le

theorem label_inv : ∀ x ∈ seeds, x⁻¹ ∈ seeds := by
  intro x hx
  simp only [seeds, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;>
    simp [seeds, inv_eq_of_mul_eq_one_right a_sq, inv_eq_of_mul_eq_one_right b_sq]

theorem whole_labels : (whole : Set P) ⊆ eventual seeds := by
  have he : (1 : P) ∈ seeds := by simp [seeds]
  apply tower_eventual (H := D) (h := D_inc)
  · intro x hx
    simpa using seeds_mul hx he
  change D ≤ fromLabels seeds he label_inv seeds_mul
  apply (Subgroup.closure_le _).mpr
  intro x hx
  apply seed_mem (S := seeds)
  exact Or.inr hx

theorem split_seed : ∀ z ∈ seeds, ∃ x ∈ two a a_sq, ∃ y ∈ two b b_sq, x*y = z := by
  intro z hz
  simp only [seeds, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨1, (two a a_sq).one_mem, 1, (two b b_sq).one_mem, one_mul _⟩
  · exact ⟨a, Or.inr rfl, 1, (two b b_sq).one_mem, mul_one _⟩
  · exact ⟨1, (two a a_sq).one_mem, b, Or.inr rfl, one_mul _⟩

theorem split_all (g : P) (hg : g ∈ whole) :
    ∃ x ∈ left, ∃ y ∈ right, x*y = g := by
  obtain ⟨n,hn⟩ := whole_labels hg
  obtain ⟨x,hx,y,hy,e⟩ := split_layer split_seed n g hn
  exact ⟨x,⟨n,hx⟩,y,⟨n,hy⟩,e⟩

theorem soluble_stage (n : ℕ) : Group.IsSolvable (stage D n) := by
  induction n with
  | zero => exact solvable_pair a b a_sq b_sq
  | succ n ih => exact solvable_up (stage D n)

theorem bounded (S : Set whole) (hS : S.Finite) :
    ∃ n, ∀ g ∈ S, (g : P) ∈ stage D n := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ h => False.elim h⟩
  | @insert x S _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := x.property
    refine ⟨n+m,?_⟩
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | h
    · exact stage_mono D_inc (Nat.le_add_left m n) hm
    · exact stage_mono D_inc (Nat.le_add_right n m) (hn g h)

theorem locally_soluble (H : Subgroup whole) (hH : H.FG) : Group.IsSolvable H := by
  obtain ⟨S,e,hS⟩ := (Subgroup.fg_iff H).mp hH
  obtain ⟨n,hn⟩ := bounded S hS
  have hs : H ≤ (stage D n).comap whole.subtype := by
    rw [← e]
    exact (Subgroup.closure_le _).mpr (fun g hg => hn g hg)
  let f : H →* stage D n := (whole.subtype.comp H.subtype).codRestrict _ (fun g => hs g.property)
  have := soluble_stage n
  apply Group.isSolvable_of_isSolvable_injective (f := f)
  intro x y e
  exact Subtype.ext (Subtype.ext (congrArg (stage D n).subtype e))

def A := left.comap whole.subtype
def B := right.comap whole.subtype

/-- Sysak's Problem 9.65 has a negative answer. -/
theorem kourovka_9_65 :
    ∃ (G : Type) (_ : Group G) (A B : Subgroup G),
      (∀ H : Subgroup G, H.FG → Group.IsSolvable H) ∧
      (∀ a : A, IsOfFinOrder a) ∧
      (∀ b : B, IsOfFinOrder b) ∧
      (∀ g : G, ∃ a : A, ∃ b : B, (a : G) * (b : G) = g) ∧
      (∃ g : G, ¬ IsOfFinOrder g) := by
  refine ⟨whole, inferInstance, A, B, locally_soluble, ?_, ?_, ?_, ?_⟩
  · intro x
    apply A.subtype_injective.isOfFinOrder_iff.mp
    apply whole.subtype_injective.isOfFinOrder_iff.mp
    exact periodic_tower (H := two a a_sq) (h := left_inc) x.property
  · intro y
    apply B.subtype_injective.isOfFinOrder_iff.mp
    apply whole.subtype_injective.isOfFinOrder_iff.mp
    exact periodic_tower (H := two b b_sq) (h := right_inc) y.property
  · intro g
    obtain ⟨x,hx,y,hy,e⟩ := split_all g g.property
    exact ⟨⟨⟨x,left_sub hx⟩,hx⟩,⟨⟨y,right_sub hy⟩,hy⟩,Subtype.ext e⟩
  · refine ⟨⟨a*b,0,D.mul_mem a_mem b_mem⟩,?_⟩
    exact fun h => infinite_ab (whole.subtype_injective.isOfFinOrder_iff.mpr h)

end K965
