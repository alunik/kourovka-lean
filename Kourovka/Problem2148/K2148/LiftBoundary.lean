import K2148.MarkedFan
import K2148.Permitted

/-!
# Marking the free outer boundary of a relation

Give each free mark its own internal edge, with the unused incoming
end collected separately.  After correction, each of the three labels
still belongs to its prescribed set.
-/

noncomputable section
namespace K2148.Marking
open Correction Polygon

variable {G C D I : Type} [Group G] [MulAction G C] [DecidableEq C] {B : ℝ}
  {M : Marking G C B} {F : D → ℝ} {A : I → ℝ}

/-- The outer walk does not have paired sides. -/
theorem free_walk (M : Marking G C B) (a : G) (xs : List G) (A : I → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (F₀ : J → ℝ),
      ∀ (D : Type) (e : J → D) (F : D → ℝ), (∀ i, F (e i) = F₀ i) →
      ∃ (w : List (RawSide G G C D I)) (extra : Multiset (Tag D I)),
        w.map RawSide.label = xs ∧ Walk M (MonoidHom.id G) F A a w ∧
        extra + boundaryTags w = ends I e := by
  induction xs generalizing a with
  | nil =>
    refine ⟨Fin 0, inferInstance, fun _ => 0, ?_⟩
    intro D e F _
    exact ⟨[], 0, rfl, .nil _, by simp [boundaryTags, ends]⟩
  | cons x xs ih =>
    obtain ⟨J, instJ, F₀, hh⟩ := ih (a * x)
    let l := M.marks a (a * x)
    refine ⟨Fin l.length ⊕ J, inferInstance, Sum.elim (fun i => (l.get i).2) F₀, ?_⟩
    intro D e F hF
    obtain ⟨w, extra, hw, walk, ho⟩ := hh D (e ∘ Sum.inr) F (fun j => hF (.inr j))
    let r := radial l (e ∘ Sum.inl)
    let s : RawSide G G C D I := ⟨a, outgoing r, x⟩
    refine ⟨s :: w, tags (incoming r) + extra, ?_, .cons rfl ?_ walk, ?_⟩
    · rw [List.map_cons, hw]
    · exact radial_signed l (e ∘ Sum.inl) F A (fun i => hF (.inl i))
    · rw [boundary_cons, ends_sum, ← ho, ← radial_ends l (e ∘ Sum.inl)]
      change _ + _ + (tags (outgoing r) + _) =
        tags (outgoing r) + tags (incoming r) + _
      ac_rfl

theorem Walk.join {a : G} {w w' : List (RawSide G G C D I)}
    (h : Walk M (MonoidHom.id G) F A a w)
    (h' : Walk M (MonoidHom.id G) F A (a * (w.map RawSide.label).prod) w') :
    Walk M (MonoidHom.id G) F A a (w ++ w') := by
  induction h with
  | nil => simpa using h'
  | cons hs hm _ ih =>
    exact .cons hs hm (ih (by simpa [mul_assoc] using h'))

omit [Group G] [MulAction G C] [DecidableEq C] in
theorem boundary_append (w w' : List (RawSide G G C D I)) :
    boundaryTags (w ++ w') = boundaryTags w + boundaryTags w' := by
  simp only [boundaryTags, List.flatMap_append, Multiset.coe_add]

private theorem side_permitted {f : C → G} {X : Set G} {s : RawSide G G C D I} {a : G}
    (hx : M.Permitted f X) (hs : s.label ∈ X) (hstart : s.start = a)
    (hmarks : signed F A s.marks = M.marks a (a * s.label))
    (e : D → ℤ) (b : I → ℤ) : (s.eval e b).updated f ∈ X := by
  apply hx s.label hs s.start (s.eval e b).marks
  rw [hstart, ← hmarks]
  simp [RawSide.eval, signed, Function.comp_def]

omit [Group G] [MulAction G C] [DecidableEq C] in
private theorem labels_cons {w : List (RawSide G G C D I)} {x : G} {xs : List G}
    (h : w.map RawSide.label = x :: xs) :
    ∃ s w', w = s :: w' ∧ s.label = x ∧ w'.map RawSide.label = xs := by
  cases w with
  | nil => simp at h
  | cons s w => exact ⟨s, w, rfl, List.cons.inj h⟩

/-- No balance condition is imposed on the free sides themselves. -/
theorem outer_corrected {f : C → G} {X Y Z : Set G}
    (hx : M.Permitted f X) (hy : M.Permitted f Y) (hz : M.Permitted f Z)
    {x y z : G} (h₁ : x ∈ X) (h₂ : y ∈ Y) (h₃ : z ∈ Z)
    {a : G} {w : List (RawSide G G C D I)} (hw : w.map RawSide.label = [x,y,z])
    (h : Walk M (MonoidHom.id G) F A a w) (e : D → ℤ) (b : I → ℤ) :
    ∃ x' ∈ X, ∃ y' ∈ Y, ∃ z' ∈ Z, corrected f e b w = x' * y' * z' := by
  obtain ⟨r, w₁, rfl, rfl, hw₁⟩ := labels_cons hw
  obtain ⟨s, w₂, rfl, rfl, hw₂⟩ := labels_cons hw₁
  obtain ⟨t, w₃, rfl, rfl, hw₃⟩ := labels_cons hw₂
  have hw' : w₃ = [] := by simpa using hw₃
  subst w₃
  cases h with
  | cons hr mr h =>
    cases h with
    | cons hs ms h =>
      cases h with
      | cons ht mt _ =>
        refine ⟨_, side_permitted hx h₁ hr mr e b, _, side_permitted hy h₂ hs ms e b,
          _, side_permitted hz h₃ ht mt e b, ?_⟩
        simp [corrected, mul_assoc]

end K2148.Marking
