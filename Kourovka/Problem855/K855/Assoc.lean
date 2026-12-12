import K855.Classes

/-! Associativity of extension products. -/
noncomputable section
namespace K855
universe u

namespace Assoc
variable {G Y Z : Type u} [Group G] [Group Y] [Group Z]
variable {A B C : QVar.{u}}

/-- The B-residual of the kernel, taken back to the original group. -/
def inner (B : QVar.{u}) (f : G →* Y) : Subgroup G :=
  (res B f.ker).map f.ker.subtype

instance inner_normal (B : QVar.{u}) (f : G →* Y) : (inner B f).Normal := by
  constructor
  intro x hx z
  obtain ⟨a, ha, rfl⟩ := hx
  let c := ((MulAut.conj z).toMonoidHom.comp f.ker.subtype).codRestrict f.ker (by
    intro u
    exact Subgroup.Normal.conj_mem (u : G) u.property z)
  exact ⟨c a, res_map c ha, rfl⟩

theorem inner_le (B : QVar.{u}) (f : G →* Y) : inner B f ≤ f.ker := by
  rintro _ ⟨a, _, rfl⟩
  exact a.property

theorem inner_iff (B : QVar.{u}) (f : G →* Y) (a : f.ker) :
    (a : G) ∈ inner B f ↔ a ∈ res B f.ker := by
  constructor
  · rintro ⟨x, hx, he⟩
    have hxa : x = a := Subtype.ext he
    exact hxa ▸ hx
  · exact fun hx => ⟨a, hx, rfl⟩

theorem inner_ker (f : G →* Y) (g : f.ker →* Z) (hA : A g.ker) (hB : B Z) :
    A (QuotientGroup.mk' (inner B f)).ker := by
  rw [QuotientGroup.ker_mk']
  let h := Subgroup.inclusion (inner_le B f)
  have hh : ∀ x, h x ∈ g.ker := by
    intro x
    have hm : h x ∈ res B f.ker := (inner_iff B f _).mp x.property
    exact mem_res.mp hm Z hB g
  refine QVar.sub hA (h.codRestrict g.ker hh) ?_
  intro x y e
  exact Subtype.ext (congrArg (fun z : g.ker => (z.1 : G)) e)

theorem inner_quot (f : G →* Y) (hy : C Y) (B : QVar.{u}) :
    Ext B C (G ⧸ inner B f) := by
  let q := QuotientGroup.mk' (inner B f)
  let d := QuotientGroup.lift (inner B f) f (inner_le B f)
  let b : f.ker →* d.ker := (q.comp f.ker.subtype).codRestrict d.ker (by
    intro x
    exact x.property)
  have hs : Function.Surjective b := by
    intro x
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (inner B f) x.1
    have h : a ∈ f.ker := by
      change d (q a) = 1
      rw [show q a = x.1 from ha]
      exact x.property
    exact ⟨⟨a, h⟩, Subtype.ext ha⟩
  have hk : b.ker = res B f.ker := by
    ext x
    rw [MonoidHom.mem_ker, ← inner_iff B f x]
    change b x = 1 ↔ _
    rw [← Subtype.val_inj]
    change q (x : G) = 1 ↔ _
    exact QuotientGroup.eq_one_iff _
  let e := (QuotientGroup.liftEquiv (res B f.ker) hs hk.symm).symm
  exact ⟨Y, inferInstance, d, QVar.sub (res_quot B f.ker) e.toMonoidHom e.injective, hy⟩

theorem comp_ker (f : G →* Y) (g : Y →* Z) (hA : A f.ker) (hB : B g.ker) :
    Ext A B (g.comp f).ker := by
  let d := (f.comp (g.comp f).ker.subtype).codRestrict g.ker (by
    intro x
    exact x.property)
  refine ⟨g.ker, inferInstance, d, ?_, hB⟩
  let e := ((g.comp f).ker.subtype.comp d.ker.subtype).codRestrict f.ker (by
    intro x
    exact congrArg (fun z : g.ker => z.1) (show d x.1 = 1 from x.property))
  refine QVar.sub hA e ?_
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.1) h))

end Assoc

theorem ext_assoc (A B C : QVar.{u}) (G : Type u) [Group G] :
    Ext (Ext A B) C G ↔ Ext A (Ext B C) G := by
  constructor
  · rintro ⟨Y, _, f, ⟨Z, _, g, hA, hB⟩, hC⟩
    exact ⟨_, _, QuotientGroup.mk' (Assoc.inner B f), Assoc.inner_ker f g hA hB,
      Assoc.inner_quot f hC B⟩
  · rintro ⟨Y, _, f, hA, Z, _, g, hB, hC⟩
    exact ⟨Z, _, g.comp f, Assoc.comp_ker f g hA hB, hC⟩

end K855
