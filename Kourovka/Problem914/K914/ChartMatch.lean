import K914.ChartRaw

set_option autoImplicit false
open scoped commutatorElement
noncomputable section
namespace K914.ChartAux
variable {G : Type*} [Group G] {A B : Subgroup G} [h : Setup A B]

theorem exists_lift (x : Row A B) :
    ∃ p : A × B, val x = (p.1 : G) * (p.2 : G)⁻¹ := by
  obtain ⟨u,hu,v,hv,hx⟩ := h.split _ (Subgroup.commutator_le_self _ (mem x))
  exact ⟨(⟨u,hu⟩, ⟨v⁻¹,B.inv_mem hv⟩), by change val x = u * (v⁻¹)⁻¹; rw [inv_inv, hx]⟩

def a (x : Row A B) : A := (exists_lift x).choose.1
def b (x : Row A B) : B := (exists_lift x).choose.2
theorem lift (x : Row A B) : val x = (a x : G) * (b x : G)⁻¹ := (exists_lift x).choose_spec

theorem lift_unique (x : Row A B) (u : A) (v : B)
    (e : val x = (u : G) * (v : G)⁻¹) : a x = u ∧ b x = v := by
  have ee : (u : G)⁻¹ * (a x : G) = (v : G)⁻¹ * (b x : G) := by
    calc
      _ = (u : G)⁻¹ * ((a x : G) * (b x : G)⁻¹) * (b x : G) := by group
      _ = _ := by rw [← lift, e]; group
  have hz := Subgroup.disjoint_def.mp h.disj
    (A.mul_mem (A.inv_mem u.property) (a x).property)
    (by rw [ee]; exact B.mul_mem (B.inv_mem v.property) (b x).property)
  refine ⟨Subtype.ext (inv_mul_eq_one.mp hz).symm, ?_⟩
  rw [ee] at hz
  exact Subtype.ext (inv_mul_eq_one.mp hz).symm

theorem same (x : Row A B) : left A B (a x) = right A B (b x) := by
  apply AddMonoid.End.ext
  intro y
  apply inj
  rw [left_val, right_val]
  have ha : (a x : G) = val x * (b x : G) := by rw [lift]; group
  have he := (h.abD _ (mem x) _ (mem (right A B (b x) y))).mul_inv_cancel
  rw [right_val] at he
  rw [ha, ← he]
  group

theorem comm_lift_left (x : Row A B) (v : B) :
    comm (a x) v = -((right A B v - 1) x) := by
  have ha : (a x : G) = val x * (b x : G) := by rw [lift]; group
  have hb := (h.abB _ (b x).property _ v.property).commutator_eq
  rw [commutatorElement_def] at hb
  change comm (a x) v = -(right A B v x - x)
  rw [neg_sub]
  apply inj
  rw [val_comm, commutatorElement_def, ha, val_sub, right_val]
  calc
    _ = val x * ((b x : G) * (v : G) * (b x : G)⁻¹ * (v : G)⁻¹) *
          (v : G) * (val x)⁻¹ * (v : G)⁻¹ := by group
    _ = _ := by rw [hb]; group

theorem comm_lift_right (u : A) (x : Row A B) :
    comm u (b x) = -((left A B u - 1) x) := by
  have hb : (b x : G) = (val x)⁻¹ * (a x : G) := by rw [lift]; group
  have ha := (h.abA _ (a x).property _ u.property).commutator_eq
  rw [commutatorElement_def] at ha
  change comm u (b x) = -(left A B u x - x)
  rw [neg_sub, sub_eq_neg_add]
  apply inj
  rw [val_comm, commutatorElement_def, hb, val_add, val_neg, left_val]
  have he := (h.abA _ (a x).property _ (A.inv_mem u.property)).mul_inv_cancel
  calc
    _ = (u : G) * (val x)⁻¹ * ((a x : G) * (u : G)⁻¹ * (a x : G)⁻¹) * val x := by group
    _ = _ := by rw [he]; group

theorem cocycleA (u v : A) (w : B) :
    comm (u * v) w = left A B u (comm v w) + comm u w := by
  apply inj
  rw [val_comm, val_add, left_val, val_comm, val_comm]
  simp only [commutatorElement_def, Subgroup.coe_mul]
  group

theorem cocycleB (u : A) (v w : B) :
    comm u (v * w) = comm u v + right A B v (comm u w) := by
  apply inj
  rw [val_comm, val_add, right_val, val_comm, val_comm]
  simp only [commutatorElement_def, Subgroup.coe_mul]
  group

theorem twistA (u v : A) (w : B) :
    (left A B u - 1) (comm v w) = (left A B v - 1) (comm u w) := by
  have e := cocycleA u v w
  rw [show u * v = v * u from Subtype.ext (h.abA _ u.property _ v.property).eq,
      cocycleA] at e
  change left A B u (comm v w) - comm v w = left A B v (comm u w) - comm u w
  rw [sub_eq_sub_iff_add_eq_add]
  exact e.symm

theorem twistB (u : A) (v w : B) :
    (right A B v - 1) (comm u w) = (right A B w - 1) (comm u v) := by
  have e := cocycleB u v w
  rw [show v * w = w * v from Subtype.ext (h.abB _ v.property _ w.property).eq,
      cocycleB] at e
  change right A B v (comm u w) - comm u w = right A B w (comm u v) - comm u v
  rw [sub_eq_sub_iff_add_eq_add, add_comm, add_comm (right _ _ w _)]
  exact e.symm

end K914.ChartAux

