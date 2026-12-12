import K2180.GenericCopy

/-! The exact family of level-one correction charts in unposed coordinates
has a common range over all selected sites. Its index set can be empty. -/
noncomputable section
namespace K2180.Generic

open Set History Ports Fibers Local
open K2179.Localized (chart Site)
open K2179.Recurrence

lemma opposite_abs (t : Site) (z : ℝ) :
    |chart (opposite t) z| = |z - center t| := by
  cases e : t.2
  · have h : chart (opposite t) z = -(z - center t) := by
      simp [chart,opposite,center,e]
      ring
    rw [h,abs_neg]
  · have h : chart (opposite t) z = z - center t := by
      simp [chart,opposite,center,e]
      ring
    rw [h]

lemma chart_same {c d : Recursion.Chart} (he : c.fn = d.fn) : c = d := by
  cases c
  cases d
  cases he
  rfl

namespace Insertion
variable {α : Type} {d : ℕ} {s : Tuple d} {a : Fin d}
  {p : Unit → Line} {T U : Sites} {A E : Pattern α} {H R : ℝ}
  {N : ℤ} {r₀ : ℕ}
  (G : Insertion s a (common (Pattern.ports U A E)) grids p) (w : Word d)

def positive (t : U.T) : Set G.I :=
  {i | i ∈ G.fibers.district w a G.sites t ∧ G.li i = 1}

def piece (t : U.T) (i : G.positive w t) : Recursion.Chart :=
  (pose (opposite t)).comp (G.box i.val)

lemma piece_eq (t : U.T) (i : G.positive w t) (z : ℝ) :
    chart t (G.piece w t i z) = G.box i.val z := chart_opposite _ _

lemma piece_sep (t : U.T) : Recursion.Separated (G.piece w t) :=
  fun _ _ _ _ h => Subtype.ext (G.sep ((pose (opposite t)).inj h))

lemma positive_countable [Countable α] (t : U.T) : Countable (G.positive w t) := by
  have : Countable G.I := G.countable.to_subtype
  infer_instance

lemma grid_level {t u : Site} {i j : G.I} (hm : G.fibers.Match (grid t u) i j) :
    G.li j = G.li i := by
  have hy := congrArg G.cover.π (hm 0)
  change G.cover.π (grid t u (G.box i 0)) = G.cover.π (G.box j 0) at hy
  rw [G.cover.proj (grid_maps G.cover t u),G.collapse,G.collapse] at hy
  let D := system s a grids (common (Pattern.ports U A E))
  let k : Labels (U.T × α) (Fin d ⊕ (Site × Site)) := .inl (.inl (.inr (t,u)))
  have ht : i.val ∈ (D k).source := openChart_source _ _
  have e := height_fixed (C := D) (f := G.f) (i := ()) (x := G.x) k ht
  change height D G.f () G.x (grid t u i.val) = _ at e
  rw [hy] at e
  exact e

variable {w}
namespace Safe
variable {P : Pair T N r₀}
  {G : Insertion s a (common (Pattern.ports P.U A E)) grids p}
  (F : Safe P G w R H)

include F

lemma piece_bound (t : P.U.T) (i : G.positive w t) (z : ℝ) :
    |G.piece w t i z| ≤ H + R + 4 := by
  change |chart (opposite t) (G.box i.val z)| ≤ _
  rw [opposite_abs]
  have h := G.cover.bounded (G.box i.val z)
  rw [G.collapse] at h
  obtain ⟨l,r⟩ := abs_le.mp h
  have ht := F.inside t i.property.1
  obtain ⟨hl,hr⟩ := F.outer t
  exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

lemma piece_subset (sep : H + 2*R + 4 + 2 < 10*P.k)
    (rule : ∀ b ∈ w, K2179.Baseline.RuleAt ternary (signed s b) (H + 2*R + 4) r₀)
    (t u : P.U.T) : range (G.piece w t) ⊆ range (G.piece w u) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj,he⟩ := (F.commutes sep rule t u).transfer G.coherent (G.grid_inputs t u)
    i.val i.property.1
  have hj' : j ∈ G.positive w u := ⟨hj,(G.grid_level he).trans i.property.2⟩
  refine ⟨⟨j,hj'⟩,?_⟩
  have eq : (G.piece w u ⟨j,hj'⟩).fn = (G.piece w t i).fn := by
    funext z
    apply (pose u).inj
    change chart u (G.piece w u _ z) = chart u (G.piece w t i z)
    rw [G.piece_eq]
    exact (he z).symm
  exact chart_same eq

theorem piece_range (sep : H + 2*R + 4 + 2 < 10*P.k)
    (rule : ∀ b ∈ w, K2179.Baseline.RuleAt ternary (signed s b) (H + 2*R + 4) r₀)
    (t u : P.U.T) : range (G.piece w t) = range (G.piece w u) :=
  Subset.antisymm (F.piece_subset sep rule t u) (F.piece_subset sep rule u t)

end Safe
end Insertion
end K2180.Generic
