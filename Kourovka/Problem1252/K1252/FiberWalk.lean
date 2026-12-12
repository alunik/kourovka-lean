import K1252.FiberTree
import K1252.Walk

/-!
Reading a free word in orbit coordinates. The tree loops give an actual free
basis for the stabilizer and arbitrary labels are tracked by their holonomies.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber
variable {D : Type} [LinearOrder D] {ι G : Type}

/-- Use the universal property to prove a predicate closed under group operations. -/
theorem wordInd (P : FreeGroup ι → Prop) (h1 : P 1)
    (hg : ∀ i, P (FreeGroup.of i))
    (hm : ∀ u v, P u → P v → P (u * v))
    (hi : ∀ u, P u → P (u⁻¹)) (w : FreeGroup ι) : P w := by
  induction w using FreeGroup.induction_on with
  | one => exact h1
  | of i => exact hg i
  | inv_of i h => exact hi _ h
  | mul a b ha hb => exact hm _ _ ha hb

section Labels
variable [Group G]

def along (X : ι → Perm D) (a : D × ι → G) (v : D) (w : FreeGroup ι) :=
  (FreeGroup.lift (lift X a) w).label v

@[simp] theorem along_one (X : ι → Perm D) (a : D × ι → G) (v : D) :
    along X a v 1 = 1 := by simp [along]

@[simp] theorem along_of (X : ι → Perm D) (a : D × ι → G) (v : D) (i : ι) :
    along X a v (FreeGroup.of i) = a (v,i) := by simp [along, lift]

theorem along_mul (X : ι → Perm D) (a : D × ι → G) (v : D) (u w : FreeGroup ι) :
    along X a v (u*w) = along X a v u * along X a (walk X v u) w := by
  simp only [along, map_mul, Wreath.label_mul, base_word, walk]

theorem along_inv (X : ι → Perm D) (a : D × ι → G) (v : D) (u : FreeGroup ι) :
    along X a v u⁻¹ = (along X a (walk X v u⁻¹) u)⁻¹ := by
  simp only [along, map_inv, Wreath.label_inv, base_word, walk]

end Labels

theorem walk_cancel (X : ι → Perm D) (v : D) (w : FreeGroup ι) :
    walk X (walk X v w) w⁻¹ = v := by rw [← walk_mul, mul_inv_cancel, walk_one]
theorem walk_cancel' (X : ι → Perm D) (v : D) (w : FreeGroup ι) :
    walk X (walk X v w⁻¹) w = v := by rw [← walk_mul, inv_mul_cancel, walk_one]

namespace Tree
variable {X : ι → Perm D} {p : D} (R : Tree X p)

@[simp] theorem walk_rep (v : D) : walk X p (R.rep v) = v := R.reaches v

@[simp] theorem walk_rep_inv (v : D) : walk X v (R.rep v)⁻¹ = p := by
  have h := walk_cancel X p (R.rep v)
  rw [R.walk_rep] at h
  exact h

/-- Insert the paths to and from the basepoint around a positive edge. -/
def loopOf (e : D × ι) := R.rep e.1 * FreeGroup.of e.2 * (R.rep (dst X e))⁻¹

def expand : FreeGroup R.Basis →* FreeGroup ι :=
  FreeGroup.lift fun e => R.loopOf e.val

def read (v : D) (w : FreeGroup ι) : FreeGroup R.Basis :=
  along X (R.extend FreeGroup.of) v w

@[simp] theorem expand_of (e : R.Basis) : R.expand (FreeGroup.of e) = R.loopOf e.val := by
  simp [expand]

theorem expand_edge (e : D × ι) :
    R.expand (R.extend FreeGroup.of e) = R.loopOf e := by
  by_cases h : R.OnTree e
  · rw [R.extend_on _ h, map_one, loopOf]
    change R.rep e.1 * FreeGroup.of e.2 = R.rep (dst X e) at h
    rw [h, mul_inv_cancel]
  · exact (congrArg R.expand (R.extend_off FreeGroup.of ⟨e,h⟩)).trans (R.expand_of ⟨e,h⟩)

@[simp] theorem walk_loopOf (e : D × ι) : walk X p (R.loopOf e) = p := by
  rw [loopOf, walk_mul, walk_mul, R.walk_rep, walk_of]
  exact R.walk_rep_inv _

theorem walk_expand (z : FreeGroup R.Basis) : walk X p (R.expand z) = p := by
  refine wordInd (fun w => walk X p (R.expand w) = p) ?_ ?_ ?_ ?_ z
  · simp
  · intro e; simp
  · intro u v hu hv
    rw [map_mul, walk_mul, hu, hv]
  · intro u hu
    rw [map_inv]
    have h := walk_cancel X p (R.expand u)
    rw [hu] at h
    exact h

theorem along_loopOf [Group G] (a : D × ι → G) (e : R.Basis) :
    along X a p (R.loopOf e.val) = R.hol a e := by
  rw [loopOf, along_mul, along_mul, walk_mul, R.walk_rep, walk_of, along_of, along_inv]
  change _ * (along X a (walk X (dst X e.val) (R.rep (dst X e.val))⁻¹) _)⁻¹ = _
  rw [R.walk_rep_inv]
  rfl

theorem along_expand [Group G] (a : D × ι → G) (z : FreeGroup R.Basis) :
    along X a p (R.expand z) = FreeGroup.lift (R.hol a) z := by
  refine wordInd (fun w => along X a p (R.expand w) = FreeGroup.lift (R.hol a) w)
    ?_ ?_ ?_ ?_ z
  · simp
  · intro e; rw [R.expand_of, FreeGroup.lift_apply_of, R.along_loopOf]
  · intro u v hu hv
    rw [map_mul, map_mul, along_mul, R.walk_expand, hu, hv]
  · intro u hu
    have hp : walk X p (R.expand u)⁻¹ = p := by rw [← map_inv, R.walk_expand]
    rw [map_inv, map_inv, along_inv, hp, hu]

theorem expand_read (v : D) (w : FreeGroup ι) :
    R.expand (R.read v w) = R.rep v * w * (R.rep (walk X v w))⁻¹ := by
  unfold read
  refine wordInd (fun u => ∀ y, R.expand (along X (R.extend FreeGroup.of) y u) =
      R.rep y * u * (R.rep (walk X y u))⁻¹) ?_ ?_ ?_ ?_ w v
  · intro y; simp
  · intro i y; rw [along_of, R.expand_edge, walk_of]; rfl
  · intro u z hu hz y
    rw [along_mul, map_mul, hu, hz, walk_mul]
    group
  · intro u hu y
    rw [along_inv, map_inv, hu, walk_cancel']
    group

theorem read_expand (z : FreeGroup R.Basis) : R.read p (R.expand z) = z := by
  rw [read, R.along_expand, R.hol_extend]
  have e : FreeGroup.lift (@FreeGroup.of R.Basis) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i; simp
  exact DFunLike.congr_fun e z

@[simp] theorem read_rep (v : D) : R.read p (R.rep v) = 1 :=
  R.transport_extend FreeGroup.of v

theorem expand_read_root (w : FreeGroup ι) :
    R.expand (R.read p w) * R.rep (walk X p w) = w := by
  rw [R.expand_read, R.root, one_mul, inv_mul_cancel_right]

theorem read_expand_rep (v : D) (z : FreeGroup R.Basis) :
    R.read p (R.expand z * R.rep v) = z := by
  unfold read
  rw [along_mul, R.walk_expand]
  change R.read p (R.expand z) * R.read p (R.rep v) = _
  rw [R.read_expand, R.read_rep, mul_one]

def coords : FreeGroup ι ≃ D × FreeGroup R.Basis where
  toFun w := (walk X p w, R.read p w)
  invFun e := R.expand e.2 * R.rep e.1
  left_inv := R.expand_read_root
  right_inv := by
    rintro ⟨v,z⟩
    change (walk X p (R.expand z * R.rep v), R.read p (R.expand z * R.rep v)) = (v,z)
    rw [walk_mul, R.walk_expand, R.walk_rep, R.read_expand_rep]

end Tree
end K1252.Fiber
