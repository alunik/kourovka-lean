import Mathlib

/-! Extending increasing bijections of dense interior samples to
closed real intervals, including both endpoints. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set Function

structure Mesh (a b : ℝ) (X : Type) [LinearOrder X] where
  ordered : a < b
  e : X → Icc a b
  mono : StrictMono e
  hits : ∀ x y : Icc a b, x < y → ∃ t, x < e t ∧ e t < y

namespace Mesh
variable {X Y : Type} [LinearOrder X] [LinearOrder Y] {a b c d : ℝ}
variable (P : Mesh a b X) (Q : Mesh c d X)

theorem test {T : Type} [LinearOrder T] {f g : Icc a b → T} (hf : StrictMono f)
    (hg : StrictMono g) (ho : Surjective f) (h : ∀ t, f (P.e t) = g (P.e t)) : f = g := by
  funext x
  obtain ⟨y,hy⟩ := ho (g x)
  rcases lt_trichotomy x y with l|e|r
  · obtain ⟨t,u,v⟩ := P.hits x y l
    have hv := hf v
    rw [h,hy] at hv
    exact False.elim ((hg u).asymm hv)
  · exact (congrArg f e).trans hy
  · obtain ⟨t,u,v⟩ := P.hits y x r
    have hu := hf u
    rw [hy,h] at hu
    exact False.elim (hu.asymm (hg v))

def lower (x : Icc a b) : Set ℝ := insert c ((fun t => (Q.e t).val) '' {t | P.e t ≤ x})

theorem nonempty (x : Icc a b) : (P.lower Q x).Nonempty := ⟨c,Or.inl rfl⟩

theorem upper (x : Icc a b) : d ∈ upperBounds (P.lower Q x) := by
  rintro t (rfl|⟨u,_,rfl⟩)
  · exact Q.ordered.le
  · exact (Q.e u).property.2

def fill (x : Icc a b) : Icc c d :=
  ⟨sSup (P.lower Q x), le_csSup ⟨d,P.upper Q x⟩ (Or.inl rfl),
    csSup_le (P.nonempty Q x) (P.upper Q x)⟩

theorem fill_mono : Monotone (P.fill Q) := by
  intro x y h
  apply csSup_le (P.nonempty Q x)
  rintro t ht
  apply le_csSup (show BddAbove (P.lower Q y) from ⟨_,P.upper Q y⟩)
  rcases ht with rfl|⟨u,hu,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨u,le_trans hu h,rfl⟩

theorem fill_at (t : X) : P.fill Q (P.e t) = Q.e t := by
  apply Subtype.ext
  apply le_antisymm
  · apply csSup_le (P.nonempty Q _)
    rintro _ (rfl|⟨u,hu,rfl⟩)
    · exact (Q.e t).property.1
    · exact Q.mono.monotone (P.mono.le_iff_le.mp hu)
  · exact le_csSup ⟨d,P.upper Q _⟩ (Or.inr ⟨t,le_refl (P.e t),rfl⟩)

theorem fill_strict : StrictMono (P.fill Q) := by
  intro x y h
  obtain ⟨t,l,r⟩ := P.hits x y h
  obtain ⟨u,tu,uy⟩ := P.hits _ _ r
  have k : P.fill Q (P.e t) < P.fill Q (P.e u) := by
    rw [fill_at,fill_at]
    exact Q.mono (P.mono.lt_iff_lt.mp tu)
  exact (P.fill_mono Q l.le).trans_lt (k.trans_le (P.fill_mono Q uy.le))

theorem back (x : Icc a b) : Q.fill P (P.fill Q x) = x := by
  have h : id = Q.fill P ∘ P.fill Q := by
    apply P.test strictMono_id ((Q.fill_strict P).comp (P.fill_strict Q)) surjective_id
    intro t
    rw [comp_apply,fill_at,fill_at]
    rfl
  exact (congrFun h x).symm

def extend : Icc a b ≃o Icc c d where
  toFun := P.fill Q
  invFun := Q.fill P
  left_inv := P.back Q
  right_inv := Q.back P
  map_rel_iff' := (P.fill_strict Q).le_iff_le

theorem extend_at (t : X) : P.extend Q (P.e t) = Q.e t := P.fill_at Q t

def reindex (e : Y ≃o X) : Mesh a b Y where
  ordered := P.ordered
  e := P.e ∘ e
  mono := P.mono.comp e.strictMono
  hits x y h := by
    obtain ⟨t,ht⟩ := P.hits x y h
    exact ⟨e.symm t,by simpa using ht⟩

end Mesh
#print axioms Mesh.extend_at
end K2180.Inflation
