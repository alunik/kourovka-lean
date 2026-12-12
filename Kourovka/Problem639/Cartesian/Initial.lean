import Cartesian.State

set_option autoImplicit false
universe u
namespace Cartesian

/-- The graph of the eventual-value map on eventually constant sequences. -/
def target (S : Type u) [Group S] : Subgroup ((ℕ → S) × S) where
  carrier := {p | EC p.1 p.2}
  one_mem' := ⟨0,fun _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b, fun i hi => ?_⟩
    change x.1 i * y.1 i = x.2 * y.2
    rw [ha i (le_trans (le_max_left _ _) hi), hb i (le_trans (le_max_right _ _) hi)]
  inv_mem' := by
    rintro x ⟨n,hn⟩
    exact ⟨n, fun i hi => congrArg Inv.inv (hn i hi)⟩

theorem initial {S : Type u} [Group S] (h : Built (target S)) : Nonempty (State S) := by
  obtain ⟨r,hr⟩ := h
  let A : Family.{u} := ⟨PUnit.{u+1},fun _ => target S,fun _ => inferInstance,fun _ => r⟩
  let H : Subgroup A.total := ⊤
  let g : H →* target S := {
    toFun := fun h => h.val PUnit.unit
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  let f := (MonoidHom.fst (ℕ → S) S).comp ((target S).subtype.comp g)
  let p := (MonoidHom.snd (ℕ → S) S).comp ((target S).subtype.comp g)
  refine ⟨⟨A,fun _ => hr,H,0,fun _ _ => Subgroup.mem_top _,f,p,fun x => (g x).property,0,?_⟩⟩
  rintro y ⟨s,hs⟩ _
  let b : target S := ⟨(y,s),hs⟩
  exact ⟨⟨fun _ => b,Subgroup.mem_top _⟩,rfl⟩

theorem State.surj {S : Type u} [Group S] (X : State S) : Function.Surjective X.p := by
  intro s
  let v := fun k : ℕ => if k < X.m then (1:S) else s
  obtain ⟨x,hx⟩ := X.full v ⟨s,X.m,fun _ h => ite_eq_right (not_lt.mpr h)⟩
    (fun _ h => ite_eq_left h)
  obtain ⟨n,hn⟩ := X.ev x
  refine ⟨x,?_⟩
  rw [← hn (max X.m n) (le_max_right _ _),hx]
  exact ite_eq_right (not_lt.mpr (le_max_left _ _))

end Cartesian
