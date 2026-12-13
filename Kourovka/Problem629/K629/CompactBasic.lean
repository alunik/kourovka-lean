import K629.Base
import K629.CompactCircle

set_option autoImplicit false
noncomputable section
namespace K629.CompactModel

abbrev j : F →+ T := ZMod.toAddCircle
def β (x y : V) : T := j (ω x y)
theorem j_inj : Function.Injective j := ZMod.toAddCircle_injective 7

@[simp] lemma β_zero_left (x : V) : β 0 x = 0 := by simp [β, ω]
@[simp] lemma β_zero_right (x : V) : β x 0 = 0 := by simp [β, ω]
@[simp] lemma β_inv (x : V) : β (-x) x = 0 := by simp [β, ω, mul_comm]
lemma β_swap (x y : V) : β y x = -β x y := by
  unfold β
  rw [← map_neg]
  congr 1
  unfold ω
  ring
lemma β_left (x y z : V) : β (x+y) z = β x z + β y z := by
  unfold β
  rw [← map_add]
  congr 1
  unfold ω
  simp only [Prod.fst_add, Prod.snd_add]
  ring
lemma β_right (x y z : V) : β x (y+z) = β x y + β x z := by
  unfold β
  rw [← map_add]
  congr 1
  unfold ω
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma dbl_j_inj {a b : F} (h : j a + j a = j b + j b) : a = b := by
  rw [← map_add, ← map_add] at h
  have k := j_inj h
  rw [← two_mul, ← two_mul] at k
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact mul_left_cancel₀ (by decide : (2 : F) ≠ 0) k

lemma β_sep {v w : V} (h : ∀ u, β v u = β w u) : v = w := by
  apply Prod.ext
  · simpa [ω,e2] using j_inj (h e2)
  · simpa [ω,e1] using j_inj (h e1)

/-- A circle extension of the finite plane. -/
@[ext] structure K where
  v : V
  t : T

instance : Group K where
  one := ⟨0,0⟩
  mul x y := ⟨x.v + y.v, x.t + y.t + β x.v y.v⟩
  inv x := ⟨-x.v, -x.t⟩
  mul_assoc x y z := by
    refine K.ext (add_assoc _ _ _) ?_
    change x.t + y.t + β x.v y.v + z.t + β (x.v + y.v) z.v =
      x.t + (y.t + z.t + β y.v z.v) + β x.v (y.v + z.v)
    rw [β_left, β_right]
    abel
  one_mul x := K.ext (zero_add x.v) (show 0 + x.t + β 0 x.v = x.t by simp)
  mul_one x := K.ext (add_zero x.v) (show x.t + 0 + β x.v 0 = x.t by simp)
  inv_mul_cancel x := K.ext (neg_add_cancel x.v)
    (show -x.t + x.t + β (-x.v) x.v = 0 by simp)

@[simp] lemma v_mul (x y : K) : (x*y).v = x.v + y.v := rfl
@[simp] lemma t_mul (x y : K) : (x*y).t = x.t + y.t + β x.v y.v := rfl
@[simp] lemma v_one : (1:K).v = 0 := rfl
@[simp] lemma t_one : (1:K).t = 0 := rfl
def z (t : T) : K := ⟨0,t⟩
def sec (v : V) : K := ⟨v,0⟩
@[simp] lemma v_z (t : T) : (z t).v = 0 := rfl
@[simp] lemma t_z (t : T) : (z t).t = t := rfl
@[simp] lemma v_sec (v : V) : (sec v).v = v := rfl
@[simp] lemma t_sec (v : V) : (sec v).t = 0 := rfl
lemma z_inj : Function.Injective z := fun _ _ h => congrArg K.t h
lemma z_add (a b : T) : z (a+b) = z a * z b := by ext <;> simp
lemma sec_mul_z (x : K) : sec x.v * z x.t = x := by ext <;> simp
lemma swap (x y : K) :
    x * y = y * x * z (β x.v y.v + β x.v y.v) := by
  apply K.ext
  · simp [add_comm]
  · simp only [t_mul, v_mul, v_z, t_z, β_zero_right, add_zero]
    rw [β_swap x.v y.v]
    abel

lemma central (x : K) : (∀ y, x*y=y*x) ↔ x.v=0 := by
  constructor
  · intro h
    apply β_sep
    intro u
    have he : z (β x.v u + β x.v u) = 1 := by
      apply mul_left_cancel (a := sec u * x)
      rw [mul_one]
      exact (swap x (sec u)).symm.trans (by rw [h])
    exact congrArg j (dbl_j_inj (a := ω x.v u) (b := ω 0 u)
      (show β x.v u + β x.v u = β 0 u + β 0 u by
        simpa only [t_z,t_one,β_zero_left,zero_add] using congrArg K.t he))
  · intro h y
    rw [swap x y,h,β_zero_left,zero_add]
    exact mul_one _

instance : TopologicalSpace K :=
  TopologicalSpace.induced (fun x : K => (x.v, x.t)) inferInstance

def prodHomeo : K ≃ₜ V × T where
  toFun x := (x.v,x.t)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace K := prodHomeo.symm.compactSpace
instance : T2Space K := prodHomeo.symm.t2Space
lemma cont_v : Continuous K.v := continuous_fst.comp prodHomeo.continuous
lemma cont_t : Continuous K.t := continuous_snd.comp prodHomeo.continuous
lemma cont_K {X : Type*} [TopologicalSpace X] {f : X → K}
    (hv : Continuous (fun x => (f x).v)) (ht : Continuous (fun x => (f x).t)) :
    Continuous f := continuous_induced_rng.mpr (hv.prodMk ht)
lemma cont_z : Continuous z := cont_K continuous_const continuous_id

lemma cont_β : Continuous (fun x : V × V => β x.1 x.2) := continuous_of_discreteTopology

instance : IsTopologicalGroup K where
  continuous_mul := by
    apply cont_K
    · exact (cont_v.comp continuous_fst).add (cont_v.comp continuous_snd)
    · change Continuous (fun x : K × K => x.1.t + x.2.t + β x.1.v x.2.v)
      have hx : Continuous (fun x : K × K => (x.1.v, x.2.v)) :=
        (cont_v.comp continuous_fst).prodMk (cont_v.comp continuous_snd)
      have ht : Continuous (fun x : K × K => x.1.t + x.2.t) :=
        (cont_t.comp continuous_fst).add (cont_t.comp continuous_snd)
      have hβ := cont_β.comp hx
      exact ht.add hβ
  continuous_inv := cont_K (f := fun x : K => x⁻¹) cont_v.neg cont_t.neg

end K629.CompactModel
