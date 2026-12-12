import Artamonov.Free
import Artamonov.Detector

/-! Construct the retract, exhibit lifts, and separate the generators. -/
set_option autoImplicit false

namespace Artamonov

def t : F := gen none ^ 3
def b (i : Index) : F := comm t (gen (some i)) ^ 4

def S : Subgroup F := Subgroup.closure (insert t (Set.range b))
abbrev P := ↥S

def T : P := ⟨t, Subgroup.subset_closure (Set.mem_insert _ _)⟩
def B (i : Index) : P :=
  ⟨b i, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩

theorem laws : M P := by
  constructor
  · intro x
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    exact free_laws.1 x.val
  · intro x y z w
    apply Subtype.ext
    exact (free_laws.2 x.val y.val z.val w.val).eq

theorem on_generators {G : Type*} [Group G] (f g : P →* G)
    (ht : f T = g T) (hb : ∀ i, f (B i) = g (B i)) : f = g := by
  apply MonoidHom.ext
  rintro ⟨x, hx⟩
  refine Subgroup.closure_induction
    (p := fun y hy => f ⟨y, hy⟩ = g ⟨y, hy⟩) ?_ ?_ ?_ ?_ hx
  · rintro y (rfl | ⟨i, rfl⟩)
    · exact ht
    · exact hb i
  · change f 1 = g 1
    rw [map_one, map_one]
  · intro y z hy hz iy iz
    change f (⟨y, hy⟩ * ⟨z, hz⟩) = g (⟨y, hy⟩ * ⟨z, hz⟩)
    rw [map_mul, map_mul, iy, iz]
  · intro y hy iy
    change f (⟨y, hy⟩ : P)⁻¹ = g (⟨y, hy⟩ : P)⁻¹
    rw [map_inv, map_inv, iy]

theorem t_sq : t ^ 2 = 1 := by
  rw [t, ← pow_mul]
  exact free_laws.1 _

theorem b_cube (i : Index) : b i ^ 3 = 1 := by
  rw [b, ← pow_mul, show 4 * 3 = 6 * 2 from rfl, pow_mul, free_laws.1, one_pow]

theorem conjugate_comm (y : F) : t * comm t y * t⁻¹ = (comm t y)⁻¹ := by
  have ht : t * t = 1 := by rw [← pow_two, t_sq]
  have hi : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  simp only [comm, mul_inv_rev, inv_inv, hi, ← mul_assoc, ht, one_mul]

theorem self_comm (i : Index) : comm T (B i) = B i := by
  apply Subtype.ext
  change t * b i * t⁻¹ * (b i)⁻¹ = b i
  have hinv : t * b i * t⁻¹ = (b i)⁻¹ := by
    rw [b, ← conj_pow, conjugate_comm, inv_pow]
  rw [hinv, ← mul_inv_rev]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_two, ← pow_succ, b_cube]

def assignment : Letter → P
  | none => T
  | some i => B i

theorem retraction : ∃ r : F →* P, r.comp S.subtype = MonoidHom.id P := by
  obtain ⟨r, hr⟩ := extend laws assignment
  have ht : r t = T := by
    rw [t, map_pow, hr]
    change T ^ 3 = T
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    change t ^ 3 = t
    rw [pow_succ, t_sq, one_mul]
  refine ⟨r, on_generators _ _ ht ?_⟩
  · intro i
    change r (b i) = B i
    rw [b, map_pow, map_comm, ht, hr]
    change comm T (B i) ^ 4 = B i
    have hc : B i ^ 3 = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow]
      exact b_cube i
    rw [self_comm, pow_succ, hc, one_mul]

theorem projective.{u,v} : Projective.{u,v} P := by
  intro A D _ _ hA _ q hq f
  obtain ⟨r, hr⟩ := retraction
  choose a ha using fun i : Letter => hq (f (r (gen i)))
  obtain ⟨g, hg⟩ := extend hA a
  have heq : q.comp g = f.comp r := by
    apply PresentedGroup.ext
    intro i
    change q (g (gen i)) = f (r (gen i))
    rw [hg, ha]
  refine ⟨g.comp S.subtype, ?_⟩
  change (q.comp g).comp S.subtype = f
  rw [heq]
  change f.comp (r.comp S.subtype) = f
  rw [hr]
  rfl

theorem normally_generated (f : P →* P) (h : f T = 1) : ∀ x, f x = 1 := by
  suffices f = 1 by intro x; rw [this, MonoidHom.one_apply]
  refine on_generators _ _ h ?_
  intro i
  have he := congrArg f (self_comm i)
  rw [map_comm, h] at he
  simpa [comm] using he.symm

theorem separated : Function.Injective B := by
  classical
  obtain ⟨D, inst, hD, a, d, ha, hd⟩ := detector
  let : Group D := inst
  intro i j h
  by_contra hij
  let v : Letter → D
    | none => a
    | some k => if i = k then d else 1
  obtain ⟨f, hf⟩ := extend hD v
  have ht : f t = a := by rw [t, map_pow, hf]; exact ha
  have he : f (b i) = f (b j) := congrArg (fun x : P => f x.val) h
  simp only [b, map_pow, map_comm, ht, hf] at he
  exact hd (by simpa [v, hij, comm] using he)

theorem large : Uncountable P := by
  have : Uncountable Index := by
    constructor
    intro hc
    obtain ⟨f, hf⟩ := exists_surjective_nat Index
    exact Function.cantor_surjective f hf
  exact separated.uncountable

end Artamonov
