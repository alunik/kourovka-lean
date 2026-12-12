import Kourovka1489.PowerGroup
import Kourovka1489.Factors

/-!
# The Lie ring of the lower central series

The component indexed by i is γ_{i+1}/γ_{i+2}. A symbol has values in the direct
sum, so the Hall–Witt identity can be projected onto a single component without
needing identifications of differently parenthesized sums of degrees.
-/

namespace Kourovka1489.Graded

open scoped commutatorElement DirectSum

variable {G : Type*} [Group G] {i j k : ℕ} {x y z : G}

instance layerComm (G : Type*) [Group G] (i : ℕ) : CommGroup (layer G i) where
  __ := (inferInstance : Group (layer G i))
  mul_comm a b := Subtype.ext (Subgroup.mem_center_iff.mp (layer_central G i b.property) a.val)

/-- The additive group of the degree i+1 factor. -/
abbrev Gr (G : Type*) [Group G] (i : ℕ) := Additive (layer G i)

/-- The integral graded group. -/
abbrev Raw (G : Type*) [Group G] := ⨁ i, Gr G i

def proj (hx : x ∈ gamma G i) : Gr G i :=
  Additive.ofMul ⟨QuotientGroup.mk' (gamma G (i+1)) x, x, hx, rfl⟩

def symb (hx : x ∈ gamma G i) : Raw G := DirectSum.of (Gr G) i (proj hx)

theorem proj_surjective (a : Gr G i) : ∃ x : G, ∃ hx : x ∈ gamma G i, proj hx = a := by
  obtain ⟨x, hx, he⟩ := a.toMul.property
  exact ⟨x, hx, congrArg Additive.ofMul (Subtype.ext he : (proj hx).toMul = a.toMul)⟩

theorem symb_congr (hx : x ∈ gamma G i) (hy : y ∈ gamma G j)
    (hij : i = j) (hxy : x = y) : symb hx = symb hy := by
  subst j y
  rfl

theorem symb_eq_iff (hx : x ∈ gamma G i) (hy : y ∈ gamma G i) :
    symb hx = symb hy ↔ x⁻¹ * y ∈ gamma G (i+1) := by
  rw [symb, symb, (DirectSum.of_injective (β := Gr G) i).eq_iff]
  constructor
  · intro h
    exact QuotientGroup.eq.mp (congrArg (fun a : Gr G i => a.toMul.val) h)
  · intro h
    exact congrArg Additive.ofMul
      (Subtype.ext (QuotientGroup.eq.mpr h) : (proj hx).toMul = (proj hy).toMul)

theorem symb_eq_zero (hx : x ∈ gamma G i) : symb hx = 0 ↔ x ∈ gamma G (i+1) := by
  have e : symb ((gamma G i).one_mem) = 0 := map_zero (DirectSum.of (Gr G) i)
  rw [← e, eq_comm, symb_eq_iff, inv_one, one_mul]

theorem proj_mul (hx : x ∈ gamma G i) (hy : y ∈ gamma G i) :
    proj ((gamma G i).mul_mem hx hy) = proj hx + proj hy :=
  congrArg Additive.ofMul
    (Subtype.ext (map_mul (QuotientGroup.mk' (gamma G (i+1))) x y) :
      (proj ((gamma G i).mul_mem hx hy)).toMul = (proj hx + proj hy).toMul)

theorem symb_mul (hx : x ∈ gamma G i) (hy : y ∈ gamma G i) :
    symb ((gamma G i).mul_mem hx hy) = symb hx + symb hy := by
  rw [symb, proj_mul hx hy, map_add]
  rfl

theorem symb_inv (hx : x ∈ gamma G i) :
    symb ((gamma G i).inv_mem hx) = -symb hx := by
  apply eq_neg_of_add_eq_zero_left
  rw [← symb_mul, symb_eq_zero, inv_mul_cancel]
  exact (gamma G (i+1)).one_mem

theorem conj_mem (hx : x ∈ gamma G i) (g : G) :
    g * x * g⁻¹ ∈ gamma G i :=
  (inferInstance : (gamma G i).Normal).conj_mem x hx g

theorem symb_conj (hx : x ∈ gamma G i) (g : G) : symb (conj_mem hx g) = symb hx := by
  apply (symb_eq_iff _ _).mpr
  apply QuotientGroup.eq.mp
  let f := QuotientGroup.mk' (gamma G (i+1))
  change f (g * x * g⁻¹) = f x
  have hc : f x ∈ Subgroup.center («prefix» G (i+1)) :=
    layer_central G i (proj hx).toMul.property
  rw [map_mul, map_mul, map_inv, Subgroup.mem_center_iff.mp hc (f g), mul_inv_cancel_right]

theorem cmem (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) : ⁅x,y⁆ ∈ gamma G (i+j+1) :=
  Power.gamma_comm G _ _ (Subgroup.commutator_mem_commutator hx hy)

theorem symb_swap (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) :
    symb (cmem hx hy) = -symb (cmem hy hx) := by
  rw [← symb_inv]
  exact symb_congr _ _ (by omega) (commutatorElement_inv _ _).symm

theorem symb_cmul_left (hx : x ∈ gamma G i) (hy : y ∈ gamma G i) (hz : z ∈ gamma G j) :
    symb (cmem ((gamma G i).mul_mem hx hy) hz) = symb (cmem hx hz) + symb (cmem hy hz) := by
  calc
    _ = symb ((gamma G _).mul_mem (conj_mem (cmem hy hz) x) (cmem hx hz)) :=
      symb_congr _ _ rfl (commutatorElement_mul_left_eq_conj_mul x y z)
    _ = _ := by rw [symb_mul (conj_mem (cmem hy hz) x) (cmem hx hz), symb_conj (cmem hy hz) x, add_comm]

theorem symb_cmul_right (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) (hz : z ∈ gamma G j) :
    symb (cmem hx ((gamma G j).mul_mem hy hz)) = symb (cmem hx hy) + symb (cmem hx hz) := by
  rw [symb_swap hx ((gamma G j).mul_mem hy hz), symb_cmul_left hy hz hx, symb_swap hy hx, symb_swap hz hx]
  abel

theorem symb_ccongr_left (hx : x ∈ gamma G i) (hy : y ∈ gamma G i) (hz : z ∈ gamma G j)
    (e : symb hx = symb hy) : symb (cmem hx hz) = symb (cmem hy hz) := by
  have hd := (symb_eq_iff hx hy).mp e
  have hd' : x⁻¹ * y ∈ gamma G i := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i) hd
  have h0 : symb (cmem hd' hz) = 0 := by
    rw [symb_eq_zero, show i+j+1+1 = (i+1)+j+1 by omega]
    exact cmem hd hz
  calc
    _ = symb (cmem ((gamma G i).mul_mem hx hd') hz) := by
      rw [symb_cmul_left hx hd' hz, h0, add_zero]
    _ = _ := symb_congr _ _ rfl (by rw [mul_inv_cancel_left])

theorem symb_ccongr {x' y' : G}
    (hx : x ∈ gamma G i) (hx' : x' ∈ gamma G i)
    (hy : y ∈ gamma G j) (hy' : y' ∈ gamma G j)
    (ex : symb hx = symb hx') (ey : symb hy = symb hy') :
    symb (cmem hx hy) = symb (cmem hx' hy') := by
  rw [symb_ccongr_left hx hx' hy ex, symb_swap hx' hy, symb_ccongr_left hy hy' hx' ey,
    symb_swap hy' hx', neg_neg]

noncomputable section

def rep (v : Gr G i) : G := (proj_surjective v).choose

theorem rep_mem (v : Gr G i) : rep v ∈ gamma G i := (proj_surjective v).choose_spec.choose

theorem proj_rep (v : Gr G i) : proj (rep_mem v) = v :=
  (proj_surjective v).choose_spec.choose_spec

theorem symb_rep (v : Gr G i) : symb (rep_mem v) = DirectSum.of (Gr G) i v := by
  rw [symb, proj_rep]

def br (v : Gr G i) (w : Gr G j) : Raw G := symb (cmem (rep_mem v) (rep_mem w))

theorem br_proj (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) :
    br (proj hx) (proj hy) = symb (cmem hx hy) :=
  symb_ccongr _ _ _ _ (symb_rep _) (symb_rep _)

theorem br_add_left (v v' : Gr G i) (w : Gr G j) :
    br (v + v') w = br v w + br v' w := by
  obtain ⟨x, hx, rfl⟩ := proj_surjective v
  obtain ⟨y, hy, rfl⟩ := proj_surjective v'
  obtain ⟨z, hz, rfl⟩ := proj_surjective w
  rw [← proj_mul hx hy, br_proj ((gamma G i).mul_mem hx hy) hz,
    br_proj hx hz, br_proj hy hz, symb_cmul_left hx hy hz]

theorem br_add_right (v : Gr G i) (w w' : Gr G j) :
    br v (w + w') = br v w + br v w' := by
  obtain ⟨x, hx, rfl⟩ := proj_surjective v
  obtain ⟨y, hy, rfl⟩ := proj_surjective w
  obtain ⟨z, hz, rfl⟩ := proj_surjective w'
  rw [← proj_mul hy hz, br_proj hx ((gamma G j).mul_mem hy hz),
    br_proj hx hy, br_proj hx hz, symb_cmul_right hx hy hz]

def right (v : Gr G i) : Raw G →+ Raw G :=
  DirectSum.toAddMonoid (β := Gr G) (fun _ => AddMonoidHom.mk' (br v) (br_add_right v))

theorem right_of (v : Gr G i) (w : Gr G j) :
    right v (DirectSum.of (Gr G) j w) = br v w := by
  rw [right, DirectSum.toAddMonoid_of]
  rfl

theorem right_add (v v' : Gr G i) : right (v + v') = right v + right v' := by
  apply DirectSum.addHom_ext
  intro j w
  rw [AddMonoidHom.add_apply, right_of, right_of, right_of, br_add_left]

def bilin : Raw G →+ Raw G →+ Raw G :=
  DirectSum.toAddMonoid (β := Gr G) (fun _ => AddMonoidHom.mk' right right_add)

theorem bilin_of (v : Gr G i) (w : Gr G j) :
    bilin (DirectSum.of (Gr G) i v) (DirectSum.of (Gr G) j w) = br v w := by
  rw [bilin, DirectSum.toAddMonoid_of]
  exact right_of v w

theorem bilin_symb (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) :
    bilin (symb hx) (symb hy) = symb (cmem hx hy) :=
  (bilin_of _ _).trans (br_proj hx hy)


@[elab_as_elim]
theorem symb_induction {P : Raw G → Prop} (a : Raw G)
    (single : ∀ (i : ℕ) (x : G) (hx : x ∈ gamma G i), P (symb hx))
    (add : ∀ b c, P b → P c → P (b + c)) : P a := by
  refine DirectSum.induction_on a ?_ ?_ add
  · have h := single 0 1 (gamma G 0).one_mem
    rwa [(symb_eq_zero _).mpr (gamma G 1).one_mem] at h
  · intro i v
    rw [← symb_rep v]
    exact single _ _ _

theorem bilin_swap (a b : Raw G) : bilin a b = -bilin b a := by
  refine symb_induction a ?_ ?_
  · intro i x hx
    refine symb_induction b ?_ ?_
    · intro j y hy
      rw [bilin_symb hx hy, bilin_symb hy hx, symb_swap hx hy]
    · intro v w hv hw
      simp only [map_add, AddMonoidHom.add_apply, hv, hw]
      abel
  · intro v w hv hw
    simp only [map_add, AddMonoidHom.add_apply, hv, hw]
    abel

theorem bilin_self (a : Raw G) : bilin a a = 0 := by
  refine symb_induction a ?_ ?_
  · intro i x hx
    rw [bilin_symb hx hx, symb_eq_zero, commutatorElement_self]
    exact (gamma G _).one_mem
  · intro v w hv hw
    simp only [map_add, AddMonoidHom.add_apply, hv, hw]
    rw [bilin_swap v w]
    abel

private theorem symb_three (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) (hz : z ∈ gamma G k)
    (hij : i = j) (hik : i = k) (he : x * y * z = 1) :
    symb hx + symb hy + symb hz = 0 := by
  subst j k
  rw [← symb_mul hx hy, ← symb_mul ((gamma G i).mul_mem hx hy) hz, symb_eq_zero, he]
  exact (gamma G _).one_mem

private theorem nested (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) (hz : z ∈ gamma G k) :
    bilin (bilin (symb hx) (symb hy)) (symb hz) =
      symb (cmem (cmem hx hy) (conj_mem hz y)) := by
  rw [← bilin_symb (cmem hx hy) (conj_mem hz y), symb_conj hz y, bilin_symb hx hy]

/-- The conjugations in Hall–Witt disappear in the graded bracket. -/
theorem symb_jacobi (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) (hz : z ∈ gamma G k) :
    bilin (bilin (symb hx) (symb hy)) (symb hz) +
      bilin (bilin (symb hy) (symb hz)) (symb hx) +
      bilin (bilin (symb hz) (symb hx)) (symb hy) = 0 := by
  rw [nested hx hy hz, nested hy hz hx, nested hz hx hy]
  exact symb_three _ _ _ (by omega) (by omega)
    (commutatorElement_commutatorElement_conj_mul x y z)

theorem bilin_leibniz (a b c : Raw G) :
    bilin a (bilin b c) = bilin (bilin a b) c + bilin b (bilin a c) := by
  refine symb_induction a ?_ ?_
  · intro i x hx
    refine symb_induction b ?_ ?_
    · intro j y hy
      refine symb_induction c ?_ ?_
      · intro k z hz
        have h := symb_jacobi hx hy hz
        rw [bilin_swap (bilin (symb hy) (symb hz)) (symb hx), bilin_swap (bilin (symb hz) (symb hx)) (symb hy), bilin_swap (symb hz) (symb hx),
          map_neg, neg_neg] at h
        apply sub_eq_zero.mp
        calc
          _ = -(bilin (bilin (symb hx) (symb hy)) (symb hz) +
                -bilin (symb hx) (bilin (symb hy) (symb hz)) +
                bilin (symb hy) (bilin (symb hx) (symb hz))) := by abel
          _ = 0 := by rw [h, neg_zero]
      · intro v w hv hw
        simp only [map_add, hv, hw]
        abel
    · intro v w hv hw
      simp only [map_add, AddMonoidHom.add_apply, hv, hw]
      abel
  · intro v w hv hw
    simp only [map_add, AddMonoidHom.add_apply, hv, hw]
    abel

instance rawLieRing (G : Type*) [Group G] : LieRing (Raw G) where
  __ := (inferInstance : AddCommGroup (Raw G))
  bracket := fun a b => bilin a b
  add_lie := by
    intro a b c
    change bilin (a+b) c = _
    rw [map_add, AddMonoidHom.add_apply]
  lie_add := fun a b c => map_add (bilin a) b c
  lie_self := bilin_self
  leibniz_lie := bilin_leibniz

theorem lie_symb (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) :
    ⁅symb hx, symb hy⁆ = symb (cmem hx hy) := bilin_symb hx hy

end
end Kourovka1489.Graded
