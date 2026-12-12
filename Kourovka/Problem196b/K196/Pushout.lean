import K196.Amalgam
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

/-!
# The universal property of an internal amalgamated free product

Two compatible homomorphisms on the factors have graphs in G × Q.
Their join projects onto G. A word reduced in the graph subgroups projects
to a reduced word in the corresponding factors of G, so the projection
has trivial kernel. Thus the join is the graph of the unique extension.
-/

namespace K196

/-- The pushout in groups of the two inclusions from the intersection.
The target group may be in any universe. -/
def AmalgamPushout.{u,v} {G : Type u} [Group G] (A : Bool → Subgroup G) : Prop :=
  ∀ (Q : Type v) [Group Q] (f : A true →* Q) (g : A false →* Q),
    f.comp (Subgroup.inclusion (show A true ⊓ A false ≤ A true from inf_le_left)) =
    g.comp (Subgroup.inclusion (show A true ⊓ A false ≤ A false from inf_le_right)) →
    ∃! h : G →* Q, h.comp (A true).subtype = f ∧ h.comp (A false).subtype = g

namespace Pushout

variable {G Q : Type*} [Group G] [Group Q]

/-- For arbitrary subgroups a product either belongs to both or can be
written as a nonempty alternating product outside their intersection. -/
def Form (B : Bool → Subgroup G) (z : G) : Prop :=
  (∀ c, z ∈ B c) ∨
    ∃ c w, w ≠ [] ∧ Reduced B c w ∧ z = w.prod

private lemma either_color (c d : Bool) : d = c ∨ d = !c := by
  cases c <;> cases d <;> simp

private lemma prepend {B : Bool → Subgroup G} {c : Bool} {a : G}
    (ha : a ∈ B c) {w : List G} (hw : Reduced B (!c) w) :
    Form B (a * w.prod) := by
  by_cases ha' : a ∈ B (!c)
  · cases w with
    | nil =>
      simp only [List.prod_nil, mul_one]
      left
      intro d
      rcases either_color c d with hside | hside <;> subst d
      · exact ha
      · exact ha'
    | cons b w =>
      simp only [Reduced, Bool.not_not] at hw
      have hne : a * b ∉ B c := fun h => hw.2.1 (((B c).mul_mem_cancel_left ha).mp h)
      right
      refine ⟨!c, (a*b) :: w, List.cons_ne_nil _ _, ?_, ?_⟩
      · simp only [Reduced, Bool.not_not]
        exact ⟨(B (!c)).mul_mem ha' hw.1, hne, hw.2.2⟩
      · rw [List.prod_cons, List.prod_cons, mul_assoc]
  · right
    exact ⟨c, a :: w, List.cons_ne_nil _ _, ⟨ha, ha', hw⟩, by rw [List.prod_cons]⟩

private lemma Form.mul_left {B : Bool → Subgroup G} {c : Bool} {a z : G}
    (hz : Form B z) (ha : a ∈ B c) : Form B (a * z) := by
  rcases hz with hz | ⟨d, w, hw, hr, rfl⟩
  · simpa only [List.prod_nil, mul_one] using
      prepend (w := []) ((B c).mul_mem ha (hz c)) (by trivial)
  rcases either_color c d with hside | hside <;> subst d
  · cases w with
    | nil => contradiction
    | cons b w =>
      obtain ⟨hb, _, htail⟩ := hr
      rw [List.prod_cons, ← mul_assoc]
      exact prepend ((B c).mul_mem ha hb) htail
  · exact prepend ha hr

theorem form_of_mem_sup (B : Bool → Subgroup G) {z : G}
    (hz : z ∈ B true ⊔ B false) : Form B z := by
  rw [Subgroup.sup_eq_closure] at hz
  induction hz using Subgroup.closure_induction_left with
  | one => exact Or.inl (fun c => (B c).one_mem)
  | mul_left x hx y _ ih =>
    rcases hx with hx | hx
    · exact ih.mul_left (c := true) hx
    · exact ih.mul_left (c := false) hx
  | inv_mul_cancel x hx y _ ih =>
    rcases hx with hx | hx
    · exact ih.mul_left ((B true).inv_mem hx)
    · exact ih.mul_left ((B false).inv_mem hx)

variable {A : Bool → Subgroup G}

/-- The graph is viewed in the ambient direct product, with first coordinate
landing in the indicated factor. -/
def graph (f : ∀ c, A c →* Q) (c : Bool) : Subgroup (G × Q) :=
  ((A c).subtype.prod (f c)).range

def Compatible (f : ∀ c, A c →* Q) : Prop :=
  ∀ c x (hx : x ∈ A c) (hx' : x ∈ A (!c)), f c ⟨x,hx⟩ = f (!c) ⟨x,hx'⟩

variable {f : ∀ c, A c →* Q}

lemma graph_iff {c : Bool} {p : G × Q} :
    p ∈ graph f c ↔ ∃ h : p.1 ∈ A c, f c ⟨p.1,h⟩ = p.2 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.property, rfl⟩
  · rintro ⟨hp, hq⟩
    exact ⟨⟨p.1,hp⟩, Prod.ext rfl hq⟩

lemma project_reduced (hc : Compatible f) {c : Bool} {w : List (G × Q)}
    (hw : Reduced (graph f) c w) : Reduced A c (w.map Prod.fst) := by
  induction w generalizing c with
  | nil => trivial
  | cons p w ih =>
    obtain ⟨hp, hp', htail⟩ := hw
    obtain ⟨h, he⟩ := graph_iff.mp hp
    refine ⟨h, ?_, ih htail⟩
    intro hother
    exact hp' (graph_iff.mpr ⟨hother, (hc c p.1 h hother).symm.trans he⟩)

private lemma prod_fst (w : List (G × Q)) : (w.map Prod.fst).prod = w.prod.1 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons]
    exact congrArg (p.1 * ·) ih

lemma kernel (hA : ProperAmalgam A) (hc : Compatible f) {p : G × Q}
    (hp : p ∈ graph f true ⊔ graph f false) (he : p.1 = 1) : p.2 = 1 := by
  rcases form_of_mem_sup _ hp with hall | ⟨c, w, hw, hr, rfl⟩
  · obtain ⟨h, hq⟩ := graph_iff.mp (hall true)
    have hone : (⟨p.1,h⟩ : A true) = 1 := Subtype.ext he
    rw [← hq, hone, map_one]
  · exact (hA.normalForm c (w.map Prod.fst) (by simpa using hw) (project_reduced hc hr)
      ((prod_fst w).trans he)).elim

lemma graph_mem (f : ∀ c, A c →* Q) (c : Bool) (x : A c) :
    ((x : G), f c x) ∈ graph f true ⊔ graph f false := by
  have h : graph f c ≤ graph f true ⊔ graph f false := by
    cases c
    · exact le_sup_right
    · exact le_sup_left
  exact h (graph_iff.mpr ⟨x.property, rfl⟩)

/-- The first projection is onto, since it contains each factor. -/
lemma total (hA : ProperAmalgam A) (f : ∀ c, A c →* Q) (x : G) :
    ∃ y, (x, y) ∈ graph f true ⊔ graph f false := by
  let H := graph f true ⊔ graph f false
  let D := H.map (MonoidHom.fst G Q)
  have hle (c : Bool) : A c ≤ D := by
    intro a ha
    exact ⟨(a, f c ⟨a, ha⟩), graph_mem f c ⟨a,ha⟩, rfl⟩
  have htop : A true ⊔ A false ≤ D := sup_le (hle true) (hle false)
  rw [hA.generate] at htop
  have hx : x ∈ H.map (MonoidHom.fst G Q) := htop (Subgroup.mem_top x)
  obtain ⟨⟨a,y⟩, hp, he⟩ := hx
  change a = x at he
  subst a
  exact ⟨y, hp⟩

lemma single_valued (hA : ProperAmalgam A) (hc : Compatible f) {x : G} {y z : Q}
    (hy : (x,y) ∈ graph f true ⊔ graph f false)
    (hz : (x,z) ∈ graph f true ⊔ graph f false) : y = z := by
  let H := graph f true ⊔ graph f false
  have he : y⁻¹ * z = 1 := kernel hA hc (H.mul_mem (H.inv_mem hy) hz) (inv_mul_cancel x)
  exact inv_mul_eq_one.mp he

/-- The graph join defines a homomorphism with the prescribed restrictions. -/
theorem extend (hA : ProperAmalgam A) (hc : Compatible f) :
    ∃ h : G →* Q, ∀ c, h.comp (A c).subtype = f c := by
  let H := graph f true ⊔ graph f false
  let v : G → Q := fun x => Classical.choose (total hA f x)
  have hv (x : G) : (x,v x) ∈ H := Classical.choose_spec (total hA f x)
  let h : G →* Q :=
    { toFun := v
      map_one' := single_valued hA hc (hv 1) H.one_mem
      map_mul' := fun a b => single_valued hA hc (hv (a*b)) (H.mul_mem (hv a) (hv b)) }
  refine ⟨h, fun c => MonoidHom.ext fun x => ?_⟩
  exact single_valued hA hc (hv x) (graph_mem f c x)

/-- Agreement on the two factors determines a homomorphism on the join. -/
theorem unique (hA : ProperAmalgam A) {h k : G →* Q}
    (ht : h.comp (A true).subtype = k.comp (A true).subtype)
    (hf : h.comp (A false).subtype = k.comp (A false).subtype) : h = k := by
  have hle : A true ⊔ A false ≤ h.eqLocus k := by
    apply sup_le
    · intro x hx
      exact DFunLike.congr_fun ht ⟨x,hx⟩
    · intro x hx
      exact DFunLike.congr_fun hf ⟨x,hx⟩
  rw [hA.generate] at hle
  exact MonoidHom.ext (fun x => hle (Subgroup.mem_top x))

end Pushout

/-- Internal generation and the alternating normal form imply the external
pushout property for the two subgroup inclusions. -/
theorem ProperAmalgam.pushout.{u,v} {G : Type u} [Group G] {A : Bool → Subgroup G}
    (hA : ProperAmalgam A) : AmalgamPushout.{u,v} A := by
  intro Q _ f g hfg
  let F : ∀ c, A c →* Q
    | true => f
    | false => g
  have hc : Pushout.Compatible F := by
    intro c x hx hy
    cases c
    · exact (DFunLike.congr_fun hfg ⟨x, hy, hx⟩).symm
    · exact DFunLike.congr_fun hfg ⟨x, hx, hy⟩
  obtain ⟨h, he⟩ := Pushout.extend hA hc
  refine ⟨h, ⟨he true, he false⟩, ?_⟩
  rintro k ⟨ht, hf⟩
  exact Pushout.unique hA (ht.trans (he true).symm) (hf.trans (he false).symm)

end K196
