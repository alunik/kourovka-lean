import K855.Classes
import K855.Compact
import K855.Assoc

noncomputable section
namespace K855
open scoped Classical
universe u
variable {G H K : Type u} [Group G] [Group H] [Group K] {A B C D : QVar.{u}}

theorem Ext.pre {S : Cls.{u}} (h : Ext A S H) (f : G →* H) (hf : Function.Injective f) :
    Ext A S G := by
  obtain ⟨Y, _, g, hker, hY⟩ := h
  refine ⟨Y, _, g.comp f, ?_, hY⟩
  let k : (g.comp f).ker →* g.ker :=
    (f.comp (g.comp f).ker.subtype).codRestrict _ (fun x => x.property)
  exact QVar.sub hker k (fun x y e => Subtype.ext (hf (congrArg Subtype.val e)))

theorem ext_pair (hG : Ext A B G) (hH : Ext A B H) : Ext A B (G × H) := by
  obtain ⟨X, _, f, hx, hX⟩ := hG
  obtain ⟨Y, _, g, hy, hY⟩ := hH
  refine ⟨X × Y, _, f.prodMap g, ?_, B.pair hX hY⟩
  let k : (f.prodMap g).ker →* f.ker × g.ker :=
    { toFun := fun z => (⟨z.val.1, congrArg Prod.fst (show f.prodMap g z.val = 1 from z.property)⟩,
        ⟨z.val.2, congrArg Prod.snd (show f.prodMap g z.val = 1 from z.property)⟩)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact QVar.sub (A.pair hx hy) k (fun x y e => Subtype.ext
    (Prod.ext (congrArg (fun t => t.1.val) e) (congrArg (fun t => t.2.val) e)))

theorem ext_left (B : QVar.{u}) (hG : A G) : Ext A B G :=
  ⟨_, _, 1, QVar.sg hG _, B.unit⟩

theorem ext_right (A : QVar.{u}) (hG : B G) : Ext A B G := by
  refine ⟨G, _, MonoidHom.id G, ?_, hG⟩
  rw [MonoidHom.ker_id]
  exact A.triv

def qprod (A B : QVar.{u}) : QVar.{u} where
  holds := Ext A B
  unit := ext_left B A.unit
  pair := ext_pair
  local_closed := local_ext

def trivialQ : QVar.{u} where
  holds G _ := Subsingleton G
  unit := inferInstance
  pair := fun {_ _ _ _} h k => by
    letI := h
    letI := k
    infer_instance
  local_closed := by
    intro G _ h
    refine ⟨fun a b => ?_⟩
    obtain ⟨Y, _, hs, f, hi, -⟩ := h {a,b}
    exact hi (by simp) (by simp) (@Subsingleton.elim Y hs _ _)

@[ext] theorem QVar.ext (h : ∀ (G : Type u) [Group G], A G ↔ B G) : A = B := by
  have hh : A.holds = B.holds := by funext G g; exact propext (h G)
  cases A; cases B
  cases hh
  rfl

theorem trivial_iff : A = trivialQ ↔ ∀ (G : Type u) [Group G], A G → Subsingleton G := by
  constructor
  · rintro rfl G _ h; exact h
  · intro h
    exact QVar.ext fun G _ => ⟨h G, fun hg => @QVar.triv G _ hg A⟩


theorem q_ne {A : QVar.{u}} (hne : A ≠ trivialQ) :
    ∃ (X : Type u) (_ : Group X), A X ∧ Nontrivial X := by
  by_contra h
  exact hne (trivial_iff.mpr fun G _ hg =>
    not_nontrivial_iff_subsingleton.mp (fun hi => h ⟨G, _, hg, hi⟩))

def Incl (A B : QVar.{u}) : Prop := ∀ (G : Type u) [Group G], A G → B G

theorem Incl.antisymm (h : Incl A B) (h' : Incl B A) : A = B :=
  QVar.ext fun G _ => ⟨h G, h' G⟩

theorem ext_res_iff : Ext A B G ↔ A (res B G) := by
  constructor
  · rintro ⟨Y, _, f, hk, hy⟩
    exact QVar.sub hk (Subgroup.inclusion (show res B G ≤ f.ker from
      fun x hx => mem_res.mp hx Y hy f)) (Subgroup.inclusion_injective _)
  · intro h
    refine ⟨_, _, QuotientGroup.mk' (res B G), ?_, res_quot B G⟩
    rwa [QuotientGroup.ker_mk']

theorem ext_res_sub (h : Ext A B H) (f : G →* H) (hi : Function.Injective f)
    (hr : ∀ x, f x ∈ res B H) : A G :=
  QVar.sub (ext_res_iff.mp h) (f.codRestrict _ hr)
    (fun _ _ e => hi (congrArg Subtype.val e))

theorem not_incl (h : ¬ Incl B D) :
    ∃ (Z : Type u) (_ : Group Z), B Z ∧ ∃ t : Z, t ∈ res D Z ∧ t ≠ 1 := by
  by_contra! hn
  refine h (fun G _ hG => QVar.sub (res_quot D G) (QuotientGroup.mk' (res D G)) ?_)
  intro x y e
  exact inv_mul_eq_one.mp (hn G _ hG (x⁻¹ * y) (QuotientGroup.eq.mp e))

theorem ext_unit_left (A : QVar.{u}) : qprod trivialQ A = A := by
  apply QVar.ext
  intro G _
  constructor
  · rintro ⟨Y, _, f, ht, hy⟩
    let : Subsingleton f.ker := ht
    apply QVar.sub hy f
    exact f.ker_eq_bot_iff.mp (bot_unique (fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : f.ker) 1)))
  · exact ext_right _

theorem ext_unit_right (A : QVar.{u}) : qprod A trivialQ = A := by
  apply QVar.ext
  intro G _
  constructor
  · rintro ⟨Y, _, f, hk, ht⟩
    let : Subsingleton Y := ht
    exact QVar.sub hk ((MonoidHom.id G).codRestrict f.ker (by intro x; exact Subsingleton.elim ..)) (by
      intro a b e; exact congrArg Subtype.val e)
  · exact ext_left _

instance : Monoid QVar.{u} where
  mul := qprod
  one := trivialQ
  one_mul := ext_unit_left
  mul_one := ext_unit_right
  mul_assoc A B C := QVar.ext fun G _ => ext_assoc A B C G


theorem approx_of {S : Cls.{u}} (h : S G) : Approx S G :=
  fun _ => ⟨G, _, h, id, Function.injective_id.injOn, fun _ _ _ _ _ => rfl⟩

theorem approx_trans {S : Cls.{u}} (h : Approx (Approx S) G) : Approx S G := by
  intro s
  obtain ⟨H, _, hH, f, hf, hm⟩ := h s
  obtain ⟨K, _, hK, g, hg, hn⟩ := hH (s.image f)
  refine ⟨K, _, hK, g ∘ f, ?_, ?_⟩
  · exact fun a ha b hb e => hf ha hb (hg (Finset.mem_image_of_mem _ ha)
      (Finset.mem_image_of_mem _ hb) e)
  · intro a ha b hb hc
    simp only [Function.comp_apply, hm _ ha _ hb hc]
    apply hn _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
    rw [← hm _ ha _ hb hc]
    exact Finset.mem_image_of_mem _ hc

def betweenQ (B D : QVar.{u}) : QVar.{u} where
  holds := Approx (SClass B D)
  unit := approx_of ⟨_, _, MonoidHom.id _, B.unit, Function.injective_id, fun x => by
    rw [Subsingleton.elim x 1, map_one]; exact Subgroup.one_mem _⟩
  pair := approx_pair
  local_closed := approx_trans

theorem between_le : Incl (betweenQ B D) B := by
  intro G _ h
  apply B.local_closed
  intro s
  obtain ⟨U, _, ⟨Y, _, f, hy, hi, -⟩, hf⟩ := h s
  exact ⟨U, _, QVar.sub hy f hi, hf⟩

theorem between_ne (h : ¬ Incl B D) : betweenQ B D ≠ 1 := by
  obtain ⟨Y, _, hy, t, ht, ne⟩ := not_incl h
  have hU : (betweenQ B D) (res D Y) := approx_of
    ⟨Y, _, (res D Y).subtype, hy, Subgroup.subtype_injective _, fun x => x.property⟩
  intro e
  have hsub := trivial_iff.mp e _ hU
  exact ne (congrArg Subtype.val (@Subsingleton.elim _ hsub (⟨t,ht⟩ : res D Y) 1))

theorem left_incl (A B : QVar.{u}) : Incl A (A * B) := fun _ _ h => ext_left B h
theorem right_incl (A B : QVar.{u}) : Incl B (A * B) := fun _ _ h => ext_right A h

theorem left_unit_of_mul (e : A * B = 1) : A = 1 :=
  trivial_iff.mpr fun G _ h => trivial_iff.mp e G (left_incl A B G h)

end K855

