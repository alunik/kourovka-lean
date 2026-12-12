import K2180.InflationChoice

/-! Select gap conjugacies by the feasible set of maps in a frame. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set Function
open scoped Classical

variable {j p q : Perm} {f g : ℝ ≃o ℝ} {U U' V V' : Set ℝ} {H K : ℝ → ℝ}

structure Works (f g : ℝ ≃o ℝ) (U V : Set ℝ) (H : ℝ → ℝ) : Prop where
  maps : MapsTo H U V
  onto : ∀ y ∈ V, ∃ x ∈ U, H x = y
  strict : StrictMonoOn H U
  conj : ∀ x ∈ U, f x ∈ U ∧ H (f x) = g (H x)

namespace Works

theorem transfer (h : Works f g U V H) (e : ∀ x, K (j x) = j (H x))
    (s : Signed j) (hu : Sends j U U') (hv : Sends j V V')
    (cf : Copies j f U) (cg : Copies j g V) : Works f g U' V' K := by
  constructor
  · intro t ht
    obtain ⟨x,rfl⟩ := j.surjective t
    rw [e]
    exact (hv _).mp (h.maps ((hu _).mpr ht))
  · intro t ht
    obtain ⟨y,rfl⟩ := j.surjective t
    obtain ⟨x,hx,k⟩ := h.onto y ((hv _).mpr ht)
    exact ⟨j x,(hu _).mp hx,by rw [e,k]⟩
  · intro t ht u hu' m
    obtain ⟨x,rfl⟩ := j.surjective t
    obtain ⟨y,rfl⟩ := j.surjective u
    have hx := (hu _).mpr ht
    have hy := (hu _).mpr hu'
    rw [e,e]
    rcases s with a | a
    · exact a (h.strict hx hy (a.lt_iff_lt.mp m))
    · exact a (h.strict hy hx (a.lt_iff_gt.mp m))
  · intro t ht
    obtain ⟨x,rfl⟩ := j.surjective t
    have hx := (hu _).mpr ht
    obtain ⟨m,k⟩ := h.conj x hx
    rw [cf _ hx,e,e,k,cg _ (h.maps hx)]
    exact ⟨(hu _).mp m,rfl⟩

def iso (h : Works f g U V H) : U ≃o V :=
  StrictMono.orderIsoOfSurjective (fun x => (⟨H x.val,h.maps x.property⟩ : V))
    (fun a b l => h.strict a.property b.property l) (by
      intro y
      obtain ⟨x,hx,k⟩ := h.onto y y.property
      exact ⟨⟨x,hx⟩,Subtype.ext k⟩)

theorem iso_at (h : Works f g U V H) (x : U) : (h.iso x).val = H x.val := rfl

theorem realize {a b c d : ℝ} (m : Transport.GapMatch f g a b c d) :
    ∃ F, Works f g (Icc a b) (Icc c d) F := by
  obtain ⟨F,hF⟩ := m
  let H : ℝ → ℝ := fun x => if h : x ∈ Icc a b then (F ⟨x,h⟩).val else x
  have onI (x : ℝ) (hx : x ∈ Icc a b) : H x = (F ⟨x,hx⟩).val := dite_eq_left hx
  refine ⟨H,⟨?_,?_,?_,?_⟩⟩
  · intro x hx
    rw [onI x hx]
    exact (F _).property
  · intro y hy
    obtain ⟨x,k⟩ := F.surjective ⟨y,hy⟩
    exact ⟨x,x.property,(onI _ x.property).trans (congrArg Subtype.val k)⟩
  · intro x hx y hy h
    rw [onI x hx,onI y hy]
    exact F.strictMono (show (⟨x,hx⟩ : Icc a b) < ⟨y,hy⟩ from h)
  · intro x hx
    obtain ⟨z,ez,kz⟩ := hF ⟨x,hx⟩
    change f x = z.val at ez
    rw [ez,onI x hx,onI _ z.property]
    exact ⟨z.property,kz.symm⟩

end Works

def framed (p : Perm) (h : ℝ → ℝ) : ℝ → ℝ := fun t => p (h (p.symm t))

theorem frame_eq (a : Aligned j p q) (h : ℝ → ℝ) (x : ℝ) :
    framed q h (j x) = j (framed p h x) := by
  have k : q.symm (j x) = p.symm x := q.symm_apply_eq.mpr (by rw [a,Equiv.apply_symm_apply])
  unfold framed
  rw [k,a]

def answers (f g : ℝ ≃o ℝ) (U V : Set ℝ) (p : Perm) :=
  {h : ℝ → ℝ | Works f g U V (framed p h)}

theorem attainable (h : ∃ F, Works f g U V F) (p : Perm) : (answers f g U V p).Nonempty := by
  obtain ⟨F,hF⟩ := h
  have e : framed p (framed p.symm F) = F := by
    funext x
    simp [framed]
  refine ⟨framed p.symm F,?_⟩
  change Works _ _ _ _ (framed p (framed p.symm F))
  rw [e]; exact hF

def best (h : ∃ F, Works f g U V F) (p : Perm) : ℝ → ℝ := framed p (pick _ (attainable h p))

theorem best_works (h : ∃ F, Works f g U V F) (p : Perm) : Works f g U V (best h p) :=
  picked _ (attainable h p)

theorem best_eq (h : ∃ F, Works f g U V F) (h' : ∃ F, Works f g U' V' F)
    (a : Aligned j p q) (s : Signed j) (hu : Sends j U U') (hv : Sends j V V')
    (cf : Copies j f U) (cg : Copies j g V) (x : ℝ) :
    best h' q (j x) = j (best h p x) := by
  have e : answers f g U V p = answers f g U' V' q := by
    ext k
    change Works f g U V (framed p k) ↔ Works f g U' V' (framed q k)
    exact ⟨fun t => t.transfer (frame_eq a k) s hu hv cf cg,
      fun t => t.transfer (frame_eq a.symm k) s.inv hu.symm hv.symm (cf.symm hu) (cg.symm hv)⟩
  unfold best
  rw [pick_same (attainable h p) (attainable h' q) e, frame_eq a]

#print axioms best_eq
#print axioms Works.realize
end K2180.Inflation
