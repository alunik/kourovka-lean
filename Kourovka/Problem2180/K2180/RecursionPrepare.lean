import K2180.RecursionWords
import K2180.Recursion

/-!
# Choosing the active charts and all site layouts before programming
-/
namespace K2180.Recursion
open Set Topology
noncomputable section

namespace Chart

theorem embedding (Y : Chart) : IsEmbedding Y := by
  rcases Y.sign with h | h
  · exact h.isEmbedding_of_ordConnected Y.convex
  · exact h.dual_left.isEmbedding_of_ordConnected Y.convex

/-- Factor a signed subinterval chart through the containing chart. -/
theorem inside_exists (Y J : Chart) (h : range J ⊆ range Y) :
    ∃ E : Chart, ∀ x, Y (E x) = J x := by
  choose f hf using fun x : ℝ => h (mem_range_self x)
  have he : (Y ∘ f) = J := funext hf
  have hc : Continuous f := Y.embedding.continuous_iff.mpr (by rw [he]; exact J.cont)
  refine ⟨⟨f,?_,hc⟩, hf⟩
  rcases Y.sign with hy | hy <;> rcases J.sign with hj | hj
  · left
    intro x y hxy
    rw [← hy.lt_iff_lt,hf,hf]
    exact hj hxy
  · right
    intro x y hxy
    rw [← hy.lt_iff_lt,hf,hf]
    exact hj hxy
  · right
    intro x y hxy
    exact hy.lt_iff_gt.mp (by rw [hf,hf]; exact hj hxy)
  · left
    intro x y hxy
    exact hy.lt_iff_gt.mp (by rw [hf,hf]; exact hj hxy)

def relative (Y J : Chart) (h : range J ⊆ range Y) : Chart :=
  (inside_exists Y J h).choose

theorem relative_on (Y J : Chart) (h : range J ⊆ range Y) (x : ℝ) :
    Y (Y.relative J h x) = J x :=
  (inside_exists Y J h).choose_spec x

end Chart

namespace Access
variable {ι κ : Type*} {Y : ι → Chart} {J : κ → Chart} {H : κ → ℤ}

abbrev Active (Y : ι → Chart) (J : κ → Chart) (H : κ → ℤ) (i : ι) :=
  {k : κ // H k = 1 ∧ range (J k) ⊆ range (Y i)}

def inside (i : ι) (j : Active Y J H i) : Chart :=
  (Y i).relative (J j.val) j.property.2

theorem inside_sep (hj : Separated J) (i : ι) :
    Separated (inside (Y := Y) (H := H) (J := J) i) := by
  intro j k x y he
  have h := congrArg (Y i) he
  rw [inside,inside,Chart.relative_on,Chart.relative_on] at h
  exact Subtype.ext (hj h)

theorem active_alignment (binary : ∀ k, H k = 0 ∨ H k = 1)
    (small : ∀ k, H k = 1 → ∃ i, range (J k) ⊆ range (Y i)) :
    Alignment Y (inside (Y := Y) (J := J) (H := H)) J H (fun _ j => j.val) where
  place _ _ _ := Chart.relative_on _ _ _ _
  active _ j := j.property.1
  cover k hk := by
    have h := (binary k).resolve_left hk
    obtain ⟨i,hi⟩ := small k h
    exact ⟨i,⟨k,h,hi⟩,rfl⟩

/-- The same three controllers work for every family of terminal values.
The assertion includes the compact interior support condition needed for
subsequent enlargement, and the formula in the global fiber coordinates. -/
theorem prepare {I O : ι → Chart} {β : ι → Type*}
    (hi : Separated I) (ho : Separated O) (hy : Separated Y)
    (hl : LocallyFinite (fun i => range (I i))) (hj : Separated J)
    (binary : ∀ k, H k = 0 ∨ H k = 1)
    (small : ∀ k, H k = 1 → ∃ i, range (J k) ⊆ range (Y i))
    (n : ∀ i, β i → ℕ) (hn : ∀ i, Function.Injective (n i)) :
    ∃ f : ∀ i, Frame (Active Y J H i) (β i),
      Alignment Y (fun i => (f i).c) J H (fun _ j => j.val) ∧
      (∀ i, (f i).S = shift inner) ∧
      (∀ i, (f i).b = inner.comp Recursion.small) ∧
      (∀ i j, (f i).t j = spare (n i j)) ∧
      ∀ (p : ∀ i, β i → Line) (W C : Line),
        Reads W I O (fun i => (Record.start (f i) (p i)).q) →
        (∀ i x, C (Y i x) = O i ((f i).b x)) →
        Controller I O Y (fun i => Record.start (f i) (p i)) W
          (paste hi (fun i => (f i).S)) C ∧
        ∀ Q : κ → Line, (∀ i (j : Active Y J H i), Q j.val = (Record.start (f i) (p i)).q) →
          read W (paste hi (fun i => (f i).S)) (paste ho (fun i => (f i).S)) C =
            paste hj (fun k => Q k ^ H k) := by
  let f := fun i => pack (inside_sep (Y := Y) (H := H) hj i) (n i) (hn i)
  have a : Alignment Y (fun i => (f i).c) J H (fun _ j => j.val) :=
    active_alignment binary small
  refine ⟨f,a,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,?_⟩
  intro p W C hw hc
  have hs : Held I (fun i => (f i).S) (paste hi (fun i => (f i).S)) :=
    guarded hi hl (fun i _ hx =>
      (pack_fixed (inside_sep (Y := Y) (H := H) hj i) (hn i) (p i) hx).2)
  refine ⟨⟨hi,ho,hy,fun i => Record.start_good _ _,hw,hs,hc⟩,?_⟩
  intro Q hq
  rw [initial hi ho hy f p hw hc]
  exact a.initial hy (fun i => (f i).sep) hj hq

#print axioms prepare
end Access
end
end K2180.Recursion
