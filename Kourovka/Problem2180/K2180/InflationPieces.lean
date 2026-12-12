import K2180.InflationTrack
import K2180.TransportGuards

/-! Gluing the canonical conjugacies. A local symmetry transporting
both cut lists in a neighborhood of a gap also transports the entire
gap and the selected map on it. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set K2179.Recurrence
open Transport (Gap Chain Markers GuardBand Pieces)
variable {f g : ℝ ≃o ℝ} {a b : ℤ → ℝ} {i : ℤ}

structure Joint (f g : ℝ ≃o ℝ) (a b : ℤ → ℝ) : Prop where
  A : Chain a
  B : Chain b
  gaps : ∀ i : ℤ, ∃ F, Works f g (Gap a i) (Gap b i) F

namespace Joint
variable (H : Joint f g a b)

def anchor (a : ℤ → ℝ) (i : ℤ) := frame (center (a i) (a (i+1)))

def pieces : Pieces a b where
  source := H.A
  dest := H.B
  localIso i := (best_works (H.gaps i) (anchor a i)).iso

def glue := H.pieces.glue

theorem cuts (i : ℤ) : H.glue (a i) = b i := H.pieces.cuts i

theorem conjugates : H.glue * f * H.glue⁻¹ = g := by
  apply H.pieces.conj
  intro i x
  obtain ⟨y,e⟩ := (best_works (H.gaps i) (anchor a i)).conj x x.property
  exact ⟨⟨f x,y⟩,rfl,e.symm⟩

theorem on_gap {x : ℝ} (hx : x ∈ Gap a i) :
    H.glue x = best (H.gaps i) (anchor a i) x :=
  H.pieces.glue_on i ⟨x,hx⟩

theorem transports {m : ℤ} {x : ℝ} (hx : x ∈ Gap a i) {j : Perm}
    (align : Aligned j (anchor a i) (anchor a m)) (sj : Signed j)
    (hu : Sends j (Gap a i) (Gap a m)) (hv : Sends j (Gap b i) (Gap b m))
    (hf : Copies j f (Gap a i)) (hg : Copies j g (Gap b i)) :
    H.glue (j x) = j (H.glue x) := by
  rw [H.on_gap ((hu _).mp hx),H.on_gap hx]
  exact best_eq _ _ align sj hu hv hf hg x

end Joint

variable {j : Perm} {u v K : ℝ}

structure Near (a b : ℤ → ℝ) (j : Perm) (i : ℤ) (u v K : ℝ) : Prop where
  forward : Tracks a b j u K
  back : Tracks a b j.symm v K
  near : ∀ x ∈ Gap a i, |x-u| ≤ K
  isom : ∀ x, |j x - v| = |x-u|

namespace Near
variable (h : Near a b j i u v K) (ha : Chain a)

include h ha in
theorem boundary (n : ℤ) (e : n = i ∨ n = i+1) :
    ∃ m, a m = j (a n) ∧ b m = j (b n) := by
  refine h.forward _ (h.near _ ?_)
  rcases e with rfl|rfl
  · exact ⟨le_rfl,(ha.step _).le⟩
  exact ⟨(ha.step _).le,le_rfl⟩

include h ha in
theorem adjacent {m n : ℤ} (l : a m < a n)
    (inside : ∀ x ∈ Ioo (a m) (a n), j.symm x ∈ Ioo (a i) (a (i+1))) :
    n = m+1 := by
  have mn := ha.strict.lt_iff_lt.mp l
  by_contra ne
  have bnd : a (m+1) ∈ Ioo (a m) (a n) := ⟨ha.step _,ha.strict (by omega)⟩
  have hi := inside _ bnd
  have e := h.isom (j.symm (a (m+1)))
  rw [Equiv.apply_symm_apply] at e
  obtain ⟨k,hk,_⟩ := h.back (m+1) (e.trans_le (h.near _ ⟨hi.1.le,hi.2.le⟩))
  rw [← hk] at hi
  have := ha.strict.lt_iff_lt.mp hi.1
  have := ha.strict.lt_iff_lt.mp hi.2
  omega

include h ha in
theorem increasing (s : StrictMono j) :
    ∃ m, a m = j (a i) ∧ b m = j (b i) ∧
      a (m+1) = j (a (i+1)) ∧ b (m+1) = j (b (i+1)) := by
  obtain ⟨m,am,bm⟩ := h.boundary ha i (.inl rfl)
  obtain ⟨n,an,bn⟩ := h.boundary ha (i+1) (.inr rfl)
  have l : a m < a n := by rw [am,an]; exact s (ha.step _)
  have k := h.adjacent ha l (by
    rintro x ⟨l,r⟩
    rw [am] at l
    rw [an] at r
    exact ⟨s.lt_iff_lt.mp (by rwa [Equiv.apply_symm_apply]),
      s.lt_iff_lt.mp (by rwa [Equiv.apply_symm_apply])⟩)
  subst n
  exact ⟨m,am,bm,an,bn⟩

include h ha in
theorem decreasing (s : StrictAnti j) :
    ∃ m, a m = j (a (i+1)) ∧ b m = j (b (i+1)) ∧
      a (m+1) = j (a i) ∧ b (m+1) = j (b i) := by
  obtain ⟨n,an,bn⟩ := h.boundary ha i (.inl rfl)
  obtain ⟨m,am,bm⟩ := h.boundary ha (i+1) (.inr rfl)
  have l : a m < a n := by rw [am,an]; exact s (ha.step _)
  have k := h.adjacent ha l (by
    rintro x ⟨l,r⟩
    rw [am] at l
    rw [an] at r
    exact ⟨s.lt_iff_gt.mp (by rwa [Equiv.apply_symm_apply]),
      s.lt_iff_gt.mp (by rwa [Equiv.apply_symm_apply])⟩)
  subst n
  exact ⟨m,am,bm,an,bn⟩

end Near

theorem sends_mono (s : StrictMono j) {m : ℤ} (l : a m = j (a i))
    (r : a (m+1) = j (a (i+1))) : Sends j (Gap a i) (Gap a m) := by
  intro x
  simp only [Gap,mem_Icc,l,r,s.le_iff_le]

theorem sends_anti (s : StrictAnti j) {m : ℤ} (l : a m = j (a (i+1)))
    (r : a (m+1) = j (a i)) : Sends j (Gap a i) (Gap a m) := by
  intro x
  simp only [Gap,mem_Icc,l,r,s.le_iff_ge,and_comm]

namespace Joint
variable (H : Joint f g a b)

theorem tr_copy {x : ℝ} (hx : x ∈ Gap a i) {k : ℤ}
    (h : Near a b (tr k) i u v K)
    (hf : Copies (tr k) f (Gap a i)) (hg : Copies (tr k) g (Gap b i))
    (e : ternary (center (a i) (a (i+1))) = ternary (center (a i) (a (i+1))+2*k)) :
    H.glue (tr k x) = tr k (H.glue x) := by
  obtain ⟨m,l,l',r,r'⟩ := h.increasing H.A (tr_mono k)
  refine H.transports hx (m := m) ?_ (.inl (tr_mono k))
    (sends_mono (tr_mono k) l r) (sends_mono (tr_mono k) l' r') hf hg
  rw [anchor,anchor,l,r,center_tr]
  exact aligned_tr rfl e

theorem rf_copy {x : ℝ} (hx : x ∈ Gap a i) {k : ℤ}
    (h : Near a b (rf k) i u v K)
    (hf : Copies (rf k) f (Gap a i)) (hg : Copies (rf k) g (Gap b i))
    (e : ternary (center (a i) (a (i+1))) = !ternary (2*k-center (a i) (a (i+1)))) :
    H.glue (rf k x) = rf k (H.glue x) := by
  obtain ⟨m,l,l',r,r'⟩ := h.decreasing H.A (rf_anti k)
  refine H.transports hx (m := m) ?_ (.inr (rf_anti k))
    (sends_anti (rf_anti k) l r) (sends_anti (rf_anti k) l' r') hf hg
  rw [anchor,anchor,l,r,center_rf]
  exact aligned_rf rfl e

end Joint
#print axioms Joint.conjugates
#print axioms Joint.tr_copy
#print axioms Joint.rf_copy
end K2180.Inflation
