import K2180.InflationPieces

/-! A uniform finite window determines the actual conjugating map before,
between and after all the cuts, also for reversed windows. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set K2179.Recurrence K2179.Baseline
open Transport (Markers GuardBand Gap Chain)
open Local (Sites Law)
variable {C : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair C D r} {M : Markers P}
variable {f g : ℝ ≃o ℝ} {R : ℝ}

theorem around {s : ℤ → ℝ} (h : GuardBand M.t R s) {x : ℝ} {n : ℤ} (hx : x ∈ Gap s n) :
    M.t (n/2)-R ≤ x ∧ x ≤ M.t (n/2+1)+R := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
  rcases hi with rfl|rfl
  · rw [show 2*i/2 = i by omega]
    exact ⟨(h.left _).trans hx.1,hx.2.trans ((h.right _).trans
      (add_le_add_left (M.chain.step i).le _))⟩
  · rw [show (2*i+1)/2 = i by omega]
    obtain ⟨l,u⟩ := hx
    rw [show 2*i+1+1=2*(i+1) by omega] at u
    exact ⟨(h.left _).trans (((h.inner _).1.trans (h.inner _).2).le.trans l),
      u.trans (((h.inner _).1.trans (h.inner _).2).le.trans (h.right _))⟩

theorem around₂ {s t : ℤ → ℝ} (a : GuardBand M.t R s) (b : GuardBand M.t R t)
    {x y z W : ℝ} {n : ℤ} (hx : x ∈ Gap s n) (hy : y ∈ Gap t n) (h : |x-z| ≤ W) :
    |y-z| ≤ W + M.bound + 2*R := by
  obtain ⟨l,u⟩ := around a hx
  obtain ⟨l',u'⟩ := around b hy
  obtain ⟨v,w⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith [M.length (n/2)],by linarith [M.length (n/2)]⟩

variable {p q k : ℤ} {n N : ℕ} {K : ℝ}

theorem copy_tr {U : Set ℝ} (h : RuleAt ternary f K n) (e : Straight ternary n p q)
    (hk : q = p+2*k) (u : ∀ x ∈ U, |x-(p:ℝ)/2| ≤ K) : Copies (tr k) f U := by
  intro x hx
  have h' := (h p q x (u x hx)).1 e
  have d : ((q:ℝ)-p)/2 = k := by rw [hk]; push_cast; ring
  rw [d] at h'
  rw [tr_val,tr_val]; exact h'

theorem copy_rf {U : Set ℝ} (h : RuleAt ternary f K n) (e : Reversed ternary n p q)
    (hk : q = 2*k-p) (u : ∀ x ∈ U, |x-(p:ℝ)/2| ≤ K) : Copies (rf k) f U := by
  intro x hx
  have h' := (h p q x (u x hx)).2 e
  have d : ((q:ℝ)+p)/2 = k := by rw [hk]; push_cast; ring
  rw [d] at h'
  rw [rf_val,rf_val]; exact h'

namespace Bands
variable (a : Bands M R f) (b : Bands M R g)

theorem tr_patch (hf : RuleAt ternary f R n) (hg : RuleAt ternary g R n)
    (hs : markerRadius P ≤ n) (hN : 2*(R+K) ≤ (N:ℝ))
    (e : Straight ternary (N+n) p q) (hk : q = p+2*k) {i : ℤ}
    (u : ∀ x ∈ Gap a.values i, |x-(p:ℝ)/2| ≤ K) :
    Near a.values b.values (tr k) i (p/2) (q/2) K := by
  refine ⟨a.track_tr b hf hg hs hN e hk,?_,u,?_⟩
  · rw [tr_inv]
    exact a.track_tr b hf hg hs hN (straight_back e) (by omega)
  · intro x
    rw [tr_val,hk]; push_cast
    congr 1; ring

theorem rf_patch (hf : RuleAt ternary f R n) (hg : RuleAt ternary g R n)
    (hs : markerRadius P ≤ n) (hN : 2*(R+K) ≤ (N:ℝ))
    (e : Reversed ternary (N+n) p q) (hk : q = 2*k-p) {i : ℤ}
    (u : ∀ x ∈ Gap a.values i, |x-(p:ℝ)/2| ≤ K) :
    Near a.values b.values (rf k) i (p/2) (q/2) K := by
  refine ⟨a.track_rf b hf hg hs hN e hk,?_,u,?_⟩
  · rw [rf_inv]
    exact a.track_rf b hf hg hs hN (reverse_back e) (by omega)
  · intro x
    rw [rf_val,hk]; push_cast
    rw [show (k:ℝ)-x-(2*k-p)/2 = -(x-p/2) by ring,abs_neg]

theorem joint (df : Display f) (dg : Display g) (pos : 0 < R)
    (wide : ∀ i, 4*R < M.t (i+1) - M.t i) : Joint f g a.values b.values := by
  have ha := a.guard.chain M.chain wide pos
  have hb := b.guard.chain M.chain wide pos
  exact ⟨ha,hb,fun i => Works.realize (gap_match df dg (ha.step i) (hb.step i)
    (a.live _) (a.live _) (b.live _) (b.live _))⟩

theorem local_glue (H : Joint f g a.values b.values) (hf : Law f) (hg : Law g) (pos : 0 < R) :
    Law H.glue := by
  have hb : 0 < (M.bound:ℝ) := by exact_mod_cast M.bound_pos
  refine ⟨⟨M.bound+R,by linarith,a.guard.bound b.guard M.chain M.length H.cuts⟩,?_⟩
  intro W
  let K := W + M.bound + 2*R
  obtain ⟨n₁,h₁⟩ := hf.windows R
  obtain ⟨n₂,h₂⟩ := hg.windows R
  obtain ⟨n₃,h₃⟩ := hf.windows K
  obtain ⟨n₄,h₄⟩ := hg.windows K
  let n := n₁+n₂+n₃+n₄+markerRadius P
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(R+K+1))
  have nk : 2*(R+K) ≤ (N:ℝ) := by linarith
  have hs : markerRadius P ≤ n := by unfold n; omega
  have fr : RuleAt ternary f R n := h₁.enlarge (by unfold n; omega)
  have gr : RuleAt ternary g R n := h₂.enlarge (by unfold n; omega)
  have fk : RuleAt ternary f K (N+n) := h₃.enlarge (by unfold n; omega)
  have gk : RuleAt ternary g K (N+n) := h₄.enlarge (by unfold n; omega)
  refine ⟨N+n,?_⟩
  intro p q x hx
  obtain ⟨i,hi⟩ := H.A.cover x
  have u (y) (hy : y ∈ Gap a.values i) : |y-(p:ℝ)/2| ≤ K :=
    around₂ a.guard a.guard hi hy hx
  have v (y) (hy : y ∈ Gap b.values i) : |y-(p:ℝ)/2| ≤ K :=
    around₂ a.guard b.guard hi hy hx
  have hcenter : (center (a.values i) (a.values (i+1))-p).natAbs ≤ N :=
    close_grid (close_center (u _ ⟨le_rfl,(H.A.step _).le⟩)
      (u _ ⟨(H.A.step _).le,le_rfl⟩)) (by linarith)

  constructor
  · intro e
    let k := (q-p)/2
    have hk : q = p+2*k := by unfold k; have := e.1; omega
    have patch := a.tr_patch b fr gr hs nk e hk u
    have s := straight_near e hk (Nat.add_le_add_right hcenter n)
    have out := H.tr_copy hi patch (copy_tr fk e hk u) (copy_tr gk e hk v) s.center
    rw [tr_val,tr_val] at out
    rw [show ((q:ℝ)-p)/2 = k by rw [hk]; push_cast; ring]
    exact out
  · intro e
    let k := (q+p)/2
    have hk : q = 2*k-p := by unfold k; have := e.1; omega
    have patch := a.rf_patch b fr gr hs nk e hk u
    have s := reverse_near e hk (Nat.add_le_add_right hcenter n)
    have out := H.rf_copy hi patch (copy_rf fk e hk u) (copy_rf gk e hk v) s.center
    rw [rf_val,rf_val] at out
    rw [show ((q:ℝ)+p)/2 = k by rw [hk]; push_cast; ring]
    exact out

end Bands

theorem match_markers (df : Display f) (dg : Display g) (hf : Law f) (hg : Law g)
    (a : Bands M R f) (b : Bands M R g) (pos : 0 < R)
    (wide : ∀ i, 4*R < M.t (i+1) - M.t i) :
    ∃ (s t : ℤ → ℝ) (H : ℝ ≃o ℝ), GuardBand M.t R s ∧ GuardBand M.t R t ∧
      RegularBand M s ∧ RegularBand M t ∧ (∀ i, H (s i) = t i) ∧
      H * f * H⁻¹ = g ∧ Law H := by
  have h := a.joint b df dg pos wide
  exact ⟨a.values,b.values,h.glue,a.guard,b.guard,a.regular hf,b.regular hg,
    h.cuts,h.conjugates,a.local_glue b h hf hg pos⟩

#print axioms match_markers
end K2180.Inflation
