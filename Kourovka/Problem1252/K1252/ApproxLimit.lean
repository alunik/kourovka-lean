import K1252.ApproxRat

/-!
A common scale for the equal-prefix classes. A limit of the normalized coordinates
has at least one strict separation. Equal-label edges starting in a single class
preserve the normalized differences in the limit.
-/

set_option autoImplicit false
noncomputable section
namespace K1252.Approx
open Filter Set Topology

variable {V B ι : Type} [Finite V] [LinearOrder V]

/-- A normalized coordinate for each vertex, centred at one representative per class. -/
theorem normalize (x : V → ℝ) (hx : StrictMono x) (p : V → B)
    (hp : ∃ a b, p a = p b ∧ a ≠ b) :
    ∃ (d : ℝ) (y : V → ℝ), 0 < d ∧ y ∈ Icc (-1) 1 ∧
      (∀ v w, p v = p w → y v - y w = (x v - x w) / d) ∧
      ∃ v w, p v = p w ∧ |y v - y w| = 1 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨a, b, hpab, hab⟩ := hp
  let _ : Nonempty V := ⟨a⟩
  let pairs : Finset (V × V) := Finset.univ.filter fun e => p e.1 = p e.2
  have mem (v w : V) : (v,w) ∈ pairs ↔ p v = p w := by simp [pairs]
  let gap (e : V × V) := |x e.1 - x e.2|
  obtain ⟨⟨v,w⟩, hvw, hmax⟩ := Finset.exists_max_image pairs gap
    ⟨(a,b), (mem _ _).mpr hpab⟩
  let d := |x v - x w|
  have hd : 0 < d := lt_of_lt_of_le
    (abs_pos.mpr (sub_ne_zero.mpr (hx.injective.ne hab))) (hmax (a,b) ((mem _ _).mpr hpab))
  let y (u : V) := (x u - x (Function.invFun p (p u))) / d
  have bound (u : V) : -1 ≤ y u ∧ y u ≤ 1 := by
    apply abs_le.mp
    unfold y
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact hmax (u, Function.invFun p (p u)) ((mem _ _).mpr Function.apply_invFun_apply.symm)
  have hdiff (i j : V) (hij : p i = p j) : y i - y j = (x i - x j) / d := by
    unfold y
    rw [hij, ← sub_div]
    ring
  have hrel := (mem _ _).mp hvw
  refine ⟨d, y, hd, ⟨fun i => (bound i).1, fun i => (bound i).2⟩,
    hdiff, v, w, hrel, ?_⟩
  rw [hdiff v w hrel, abs_div, abs_of_pos hd]
  exact div_self hd.ne'


/-- The limiting scaled coordinates respect the old order within each block,
and they separate at least one pair of previously tied vertices. -/
theorem scale_limit (x : ℕ → V → ℝ) (hx : ∀ k, StrictMono (x k)) (p : V → B)
    (hp : ∃ a b, p a = p b ∧ a ≠ b) :
    ∃ y : V → ℝ,
      (∀ a b, p a = p b → a < b → y a ≤ y b) ∧
      (∃ a b, p a = p b ∧ y a ≠ y b) ∧
      ∀ a b c d, p a = p b → p c = p d → a ≠ b →
        Tendsto (fun k => (x k c - x k d) / (x k a - x k b)) atTop (𝓝 1) →
        y c - y d = y a - y b := by
  choose unit z hpos hb hd he using fun k => normalize (x k) (hx k) p hp
  obtain ⟨y, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have ht (v : V) : Tendsto (fun k => z (φ k) v) atTop (𝓝 (y v)) :=
    tendsto_pi_nhds.mp hlim v
  refine ⟨y, ?_, ?_, ?_⟩
  · intro a b hab hlt
    apply le_of_tendsto_of_tendsto' (ht a) (ht b)
    intro k
    apply sub_nonpos.mp
    rw [hd _ _ _ hab]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hx _ hlt).le)) (hpos _).le
  · by_contra! hn
    have hall : ∀ᶠ k in atTop, ∀ a b, p a = p b → |z (φ k) a - z (φ k) b| < 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      by_cases eq : p a = p b
      · have lt : |y a - y b| < 1 := by rw [hn a b eq, sub_self, abs_zero]; norm_num
        filter_upwards [((ht a).sub (ht b)).abs.eventually (eventually_lt_nhds lt)] with k hk _
        exact hk
      · exact Eventually.of_forall fun _ h => (eq h).elim
    obtain ⟨k, hk⟩ := hall.exists
    obtain ⟨a,b,h₁,h₂⟩ := he (φ k)
    exact (hk a b h₁).ne h₂
  · intro a b c d hab hcd hne hrat
    have hprod := (hrat.comp hφ.tendsto_atTop).mul ((ht a).sub (ht b))
    have hid (k : ℕ) :
        (x (φ k) c - x (φ k) d) / (x (φ k) a - x (φ k) b) *
          (z (φ k) a - z (φ k) b) = z (φ k) c - z (φ k) d := by
      have hh : x (φ k) a - x (φ k) b ≠ 0 :=
        sub_ne_zero.mpr ((hx _).injective.ne hne)
      rw [hd _ _ _ hab, hd _ _ _ hcd, ← mul_div_assoc, div_mul_cancel₀ _ hh]
    have hother : Tendsto (fun k => z (φ k) c - z (φ k) d) atTop (𝓝 (y a - y b)) := by
      rw [one_mul] at hprod
      exact hprod.congr' (Eventually.of_forall hid)
    exact tendsto_nhds_unique ((ht c).sub (ht d)) hother

end K1252.Approx

