import Mathlib

namespace K1798

universe u

/-- Each subgroup of a group embedded in the center gives a distinct normal
subgroup of the ambient group. -/
private theorem countable_of_central_embedding {A L : Type u} [Group A] [Group L]
    (f : A →* L) (hf : Function.Injective f) (hcentral : ∀ a g, g * f a = f a * g)
    (hcount : Countable {D : Subgroup L // D.Normal}) : Countable (Subgroup A) := by
  have hn (D : Subgroup A) : (D.map f).Normal := by
    apply Subgroup.normal_of_le_center
    rintro _ ⟨a, _, rfl⟩
    exact Subgroup.mem_center_iff.mpr (hcentral a)
  let F : Subgroup A → {D : Subgroup L // D.Normal} := fun D => ⟨D.map f, hn D⟩
  have hinj : Function.Injective F := by
    intro D E h
    exact Subgroup.map_injective hf (congrArg Subtype.val h)
  let _ := hcount
  exact hinj.countable

/-- Apply the abelian square criterion to a central subgroup via its
coordinatewise embedding in the ambient square. -/
theorem center_square {Q : Type u} [Group Q] (H Z : Subgroup Q) (hz : Z ≤ H)
    (hc : Z ≤ Subgroup.centralizer (H : Set Q))
    (hcount : Countable {D : Subgroup (H × H) // D.Normal})
    (hab : ∀ {A : Type u} [CommGroup A], Countable (Subgroup (A × A)) → Group.FG A) :
    Group.FG Z := by
  let _ : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun x y => Subtype.ext (hc y.property x.val (hz x.property)) }
  apply hab (A := Z)
  let f : Z →* H := Subgroup.inclusion hz
  have hf : Function.Injective f := Subgroup.inclusion_injective hz
  have hcomm (z : Z) (h : H) : h * f z = f z * h :=
    Subtype.ext (hc z.property h.val h.property)
  refine countable_of_central_embedding (f.prodMap f) ?_ ?_ hcount
  · intro x y h
    exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
  · intro z h
    exact Prod.ext (hcomm z.1 h.1) (hcomm z.2 h.2)

end K1798
