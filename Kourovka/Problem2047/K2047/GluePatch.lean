import K2047.Base

/-!
Clopen pieces of the Cantor space can be glued using continuity on closed sets.
At the final step compactness gives continuity of the inverse.
-/
noncomputable section
open Set

namespace K2047.Glue

abbrev IsoSupply := ∀ s t : Set X, IsClopen s → s.Nonempty → IsClopen t →
    t.Nonempty → Nonempty (s ≃ₜ t)

structure Patch (s t : Set X) (f : X → X) : Prop where
  src : IsClopen s
  dst : IsClopen t
  cont : ContinuousOn f s
  bij : BijOn f s t

variable {s t u v : Set X} {f g : X → X}

theorem Patch.join (p : Patch s t f) (q : Patch u v g)
    (ds : Disjoint s u) (dt : Disjoint t v) :
    ∃ h, Patch (s ∪ u) (t ∪ v) h ∧ EqOn h f s ∧ EqOn h g u := by
  classical
  let h := s.piecewise f g
  have hf : EqOn h f s := s.piecewise_eqOn f g
  have hg : EqOn h g u := fun _ hu =>
    s.piecewise_eq_of_notMem f g (disjoint_left.mp ds.symm hu)
  refine ⟨h, ?_, hf, hg⟩
  have b₁ := p.bij.congr hf.symm
  have b₂ := q.bij.congr hg.symm
  refine ⟨p.src.union q.src, p.dst.union q.dst,
    (p.cont.congr hf).union_of_isClosed (q.cont.congr hg) p.src.isClosed q.src.isClosed,
    b₁.union b₂ ?_⟩
  intro x hx y hy e
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact b₁.injOn hx hy e
  · exact False.elim (disjoint_left.mp dt (b₁.mapsTo hx) (e.symm ▸ b₂.mapsTo hy))
  · exact False.elim (disjoint_left.mp dt (b₁.mapsTo hy) (e ▸ b₂.mapsTo hx))
  · exact b₂.injOn hx hy e

theorem fromIso (iso : IsoSupply) (hs : IsClopen s) (ns : s.Nonempty)
    (ht : IsClopen t) (nt : t.Nonempty) : ∃ f, Patch s t f := by
  classical
  obtain ⟨e⟩ := iso s t hs ns ht nt
  let f : X → X := fun x => if h : x ∈ s then (e ⟨x,h⟩).val else x
  have hf (x : X) (hx : x ∈ s) : f x = (e ⟨x,hx⟩).val := dite_eq_left hx
  refine ⟨f, hs, ht, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have eq : s.domRestrict f = fun x => (e x).val := funext fun x => hf x x.property
    rw [eq]
    exact continuous_subtype_val.comp e.continuous
  · intro x hx
    rw [hf x hx]
    exact (e ⟨x,hx⟩).property
  · intro x hx y hy h
    rw [hf x hx, hf y hy] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x, x.property, (hf x x.property).trans (congrArg Subtype.val hx)⟩

theorem Patch.fill (p : Patch s t f) (iso : IsoSupply) (hu : IsClopen u)
    (hs : s ⊆ u) (ht : t ⊆ u) (ns : (u \ s).Nonempty) (nt : (u \ t).Nonempty) :
    ∃ h, Patch u u h ∧ EqOn h f s := by
  obtain ⟨g,q⟩ := fromIso iso (hu.diff p.src) ns (hu.diff p.dst) nt
  obtain ⟨h,ph,he,_⟩ := p.join q disjoint_sdiff_right disjoint_sdiff_right
  rw [union_sdiff_cancel hs, union_sdiff_cancel ht] at ph
  exact ⟨h,ph,he⟩

theorem Patch.finish (p : Patch s t f) (q : Patch u v g)
    (ds : Disjoint s u) (dt : Disjoint t v) (es : s ∪ u = univ) (et : t ∪ v = univ) :
    ∃ h : X ≃ₜ X, EqOn h f s ∧ EqOn h g u := by
  obtain ⟨h,ph,hf,hg⟩ := p.join q ds dt
  rw [es,et] at ph
  let e := Equiv.ofBijective h (bijOn_univ.mp ph.bij)
  have he : Continuous e := continuousOn_univ.mp ph.cont
  exact ⟨he.homeoOfEquivCompactToT2,hf,hg⟩

end K2047.Glue
