import K2179.Barriers
import K2179.LocalRules

/-!
# Signed words on the labelled real line

Labels have doubled integer coordinates. Around a centre a/2 we compare
the action on a whole interval of radius M. A single finite label radius
must work for every centre, in both the direct and the reflected charts.

The rule is stable under composition and inversion. For any finite word
one common window copies every step of the trajectory. Quasiperiodicity
then supplies moves in both directions with bounded gaps, including room
for all intermediate positions.
-/

namespace K2179.Baseline

open K2179.Recurrence K2179.Barriers
open K2179.LocalRules
open K2179.Localized (Site chart I₀ region Placed)
open K2179.Selectors (word word_eq)

noncomputable section

variable {ρ : Labels} {f g : Line} {M : ℝ} {r s : ℕ}

/-- A label match at a and b transports the line displacement on the
whole M-neighbourhood of a/2. Reflection changes its sign. -/
def RuleAt (ρ : Labels) (f : Line) (M : ℝ) (r : ℕ) : Prop :=
  ∀ (a b : ℤ) (x : ℝ), |x - (a : ℝ) / 2| ≤ M →
    (Straight ρ r a b →
      f (x + ((b : ℝ) - a) / 2) = f x + ((b : ℝ) - a) / 2) ∧
    (Reversed ρ r a b →
      f (((b : ℝ) + a) / 2 - x) = ((b : ℝ) + a) / 2 - f x)

/-- The displacement bound is global. The label radius may depend on
the physical radius, but is independent of the two centres. -/
structure Rule (ρ : Labels) (f : Line) : Prop where
  bounded : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x - x| ≤ D
  windows : ∀ M : ℝ, ∃ r : ℕ, RuleAt ρ f M r

theorem RuleAt.enlarge (h : RuleAt ρ f M r) (hs : r ≤ s) : RuleAt ρ f M s := by
  intro a b x hx
  obtain ⟨ht, hc⟩ := h a b x hx
  exact ⟨fun e => ht ⟨e.1, fun i hi => e.2 i (hi.trans hs)⟩,
    fun e => hc ⟨e.1, fun i hi => e.2 i (hi.trans hs)⟩⟩

theorem Rule.one (ρ : Labels) : Rule ρ 1 := by
  refine ⟨⟨0, le_rfl, fun x => ?_⟩, fun M => ⟨0, ?_⟩⟩
  · change |x - x| ≤ (0 : ℝ)
    simp
  · exact fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩

theorem Rule.mul (hf : Rule ρ f) (hg : Rule ρ g) : Rule ρ (f * g) := by
  obtain ⟨D, hD, hd⟩ := hf.bounded
  obtain ⟨E, hE, he⟩ := hg.bounded
  refine ⟨⟨D + E, add_nonneg hD hE, fun x => ?_⟩, ?_⟩
  · exact (abs_sub_le (f (g x)) (g x) x).trans (add_le_add (hd _) (he _))
  intro M
  obtain ⟨r, hr⟩ := hf.windows (E + M)
  obtain ⟨s, hs⟩ := hg.windows M
  refine ⟨max r s, ?_⟩
  intro a b x hx
  have hy := (abs_sub_le (g x) x ((a : ℝ) / 2)).trans (add_le_add (he x) hx)
  obtain ⟨tf, cf⟩ := hr.enlarge (le_max_left r s) a b (g x) hy
  obtain ⟨tg, cg⟩ := hs.enlarge (le_max_right r s) a b x hx
  constructor
  · intro e
    change f (g _) = f (g x) + _
    rw [tg e, tf e]
  · intro e
    change f (g _) = _ - f (g x)
    rw [cg e, cf e]

theorem Rule.inv (hf : Rule ρ f) : Rule ρ f⁻¹ := by
  obtain ⟨D, hD, hd⟩ := hf.bounded
  have hi := inv_displacement hd
  refine ⟨⟨D, hD, hi⟩, ?_⟩
  intro M
  obtain ⟨r, hr⟩ := hf.windows (D + M)
  refine ⟨r, ?_⟩
  intro a b x hx
  have hy := (abs_sub_le (f⁻¹ x) x ((a : ℝ) / 2)).trans (add_le_add (hi x) hx)
  obtain ⟨ht, hc⟩ := hr a b (f⁻¹ x) hy
  have cancel (z : ℝ) : f (f⁻¹ z) = z := f.apply_symm_apply z
  constructor
  · intro e
    apply f.injective
    rw [cancel, ht e, cancel]
  · intro e
    apply f.injective
    rw [cancel, hc e, cancel]

variable {α : Type*} {F : α → Line} {w : List α} {x : ℝ}

theorem Rule.signed (hF : ∀ i, Rule ρ (F i)) (σ : α → Bool) (i : α) :
    Rule ρ (signed σ F i) := by
  unfold Barriers.signed
  split
  · exact (hF i).inv
  · exact hF i

theorem Rule.eval (hF : ∀ i, Rule ρ (F i)) (w : List α) : Rule ρ (eval F w) := by
  induction w with
  | nil => exact Rule.one ρ
  | cons a t ih => exact (hF a).mul ih

/-- Only the finitely many letters present in w need a common bound. -/
theorem word_budget (hF : ∀ i, Rule ρ (F i)) (w : List α) :
    ∃ L : ℝ, 0 ≤ L ∧ Budget F w L := by
  have bounds (u : List α) : ∃ D : ℝ, 0 ≤ D ∧ ∀ i ∈ u, ∀ z, |F i z - z| ≤ D := by
    induction u with
    | nil => exact ⟨0, le_rfl, by simp⟩
    | cons a t ih =>
      obtain ⟨D, hD, hd⟩ := (hF a).bounded
      obtain ⟨E, _, he⟩ := ih
      refine ⟨max D E, hD.trans (le_max_left _ _), ?_⟩
      intro i hi z
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (hd z).trans (le_max_left _ _)
      · exact (he i hi z).trans (le_max_right _ _)
  obtain ⟨D, hD, hd⟩ := bounds w
  exact ⟨w.length * D, mul_nonneg (Nat.cast_nonneg _) hD, budget_of_letters hD hd le_rfl⟩

theorem word_windows (hF : ∀ i, Rule ρ (F i)) (w : List α) (M : ℝ) :
    ∃ r : ℕ, ∀ i ∈ w, RuleAt ρ (F i) M r := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨r, hr⟩ := (hF a).windows M
    obtain ⟨s, hs⟩ := ih
    refine ⟨max r s, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hr.enlarge (le_max_left _ _)
    · exact (hs i hi).enlarge (le_max_right _ _)

/-- Translate or reflect an entire trajectory by copying one window at
the origin. The budget includes the input of each letter. -/
theorem trajectory_copies (hρ : QuasiPeriodic ρ) (hF : ∀ i, Rule ρ (F i))
    {L : ℝ} (hL : Budget F w L) (x : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : ℝ, ∃ t c : ℝ,
      x + t ∈ Set.Icc a (a + R) ∧ c - x ∈ Set.Icc a (a + R) ∧
      Copy F w x (fun y => y + t) ∧ Copy F w x (fun y => c - y) := by
  obtain ⟨r, hr⟩ := word_windows hF w (L + |x|)
  have step (p : List α) (i : α) (q : List α) (e : p ++ (i :: q) = w) (j : ℤ) :=
    hr i (by rw [← e]; simp) 0 j (eval F q x) (by
      have h := hL x (p ++ [i]) q (by simpa using e)
      simpa using (abs_sub_le (eval F q x) x 0).trans
        (add_le_add h (le_refl |x - 0|)))
  apply hρ.real_copies r x (fun t => Copy F w x (fun y => y + t))
    (fun c => Copy F w x (fun y => c - y))
  · intro j hj p i q e
    simpa using (step p i q e j).1 hj
  · intro j hj p i q e
    simpa using (step p i q e j).2 hj

theorem witnesses (hρ : QuasiPeriodic ρ) (hF : ∀ i, Rule ρ (F i))
    (hm : eval F w x ≠ x) :
    ∃ H : ℝ, 0 < H ∧ Witnesses F w H := by
  obtain ⟨L, hL, budget⟩ := word_budget hF w
  obtain ⟨R, hR, copies⟩ := trajectory_copies hρ hF budget x
  exact ⟨R + 2 * L + 1, by linarith, witnesses_of_copies budget hm copies (by linarith)⟩

theorem signed_witnesses (hρ : QuasiPeriodic ρ) (hF : ∀ i, Rule ρ (F i))
    (σ : α → Bool) (hm : eval (signed σ F) w x ≠ x) :
    ∃ H : ℝ, 0 < H ∧ Witnesses (signed σ F) w H :=
  witnesses hρ (Rule.signed hF σ) hm

theorem free_witnesses (hρ : QuasiPeriodic ρ) (hF : ∀ i, Rule ρ (F i))
    {u : List (α × Bool)} (hm : FreeGroup.lift F (FreeGroup.mk u) x ≠ x) :
    ∃ H : ℝ, 0 < H ∧
      Witnesses (signed (fun i : α × Bool => !i.2) (fun i => F i.1)) u H := by
  apply signed_witnesses (w := u) (x := x) hρ (fun i : α × Bool => hF i.1)
  rwa [eval_free]

/-! ## Actual placements on the line -/

variable {C : Set Site} {a b : ℤ} {N : ℕ}

private theorem reverse_swap (h : Reversed ρ r a b) : Reversed ρ r b a := by
  refine ⟨h.1.symm, ?_⟩
  intro i hi
  have e := h.2 (-i) (by omega)
  rw [show a + -i = a - i by omega, show b - -i = b + i by omega] at e
  rw [e, Bool.not_not]

private theorem straight_words (h : Straight ρ r a b) (d : Bool) :
    word ρ r ⟨a, d⟩ = word ρ r ⟨b, d⟩ := by
  cases d
  · refine word_eq.mpr ⟨h.1, ?_⟩
    intro i hi
    simpa [Selectors.sign, sub_eq_add_neg] using congrArg Bool.not (h.2 (-i) (by omega))
  · exact straight_iff_frontWord.mp h

private theorem reverse_words (h : Reversed ρ r a b) (d : Bool) :
    word ρ r ⟨a, d⟩ = word ρ r ⟨b, !d⟩ := by
  cases d
  · exact (reversed_iff_backWord.mp (reverse_swap h)).symm
  · exact reversed_iff_backWord.mp h

/-- A copy of the entire selected chart is only required when it
contains the point under consideration. -/
private def Carries (C : Set Site) (φ : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ p ∈ C, ∀ t ∈ I₀, chart p t = x →
    ∃ q ∈ C, ∀ u : ℝ, chart q u = φ (chart p u)

private theorem placed_transport (h : Placed C I₀ f g) {φ ψ : ℝ → ℝ}
    (hx : Carries C φ x) (hy : Carries C ψ (φ x)) (hc : ψ (φ x) = x) :
    g (φ x) = φ (g x) := by
  by_cases hs : x ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hs
    obtain ⟨q, hq, e⟩ := hx p hp t ht rfl
    rw [h.inside p hp t ht, ← e t, h.inside q hq t ht, e]
  · rw [h.outside x hs]
    apply h.outside
    rintro ⟨p, hp, t, ht, he⟩
    obtain ⟨q, hq, e⟩ := hy p hp t ht he
    exact hs ⟨q, hq, t, ht, (e t).trans ((congrArg ψ he).trans hc)⟩

private theorem close_center (hN : 2 * M + 4 ≤ (N : ℝ))
    (hx : |x - (a : ℝ) / 2| ≤ M) {p : Site} {t : ℝ}
    (ht : t ∈ I₀) (e : chart p t = x) : (2 * p.1 - a).natAbs ≤ N := by
  change -2 < t ∧ t < 2 at ht
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  have hp : (p.1 : ℝ) - 2 < x ∧ x < (p.1 : ℝ) + 2 := by
    unfold chart at e
    split at e <;> constructor <;> linarith [ht.1, ht.2]
  have lo : -(N : ℤ) ≤ 2 * p.1 - a := by
    exact_mod_cast (show -(N : ℝ) ≤ 2 * (p.1 : ℝ) - a by linarith [hp.2])
  have hi : 2 * p.1 - a ≤ (N : ℤ) := by
    exact_mod_cast (show 2 * (p.1 : ℝ) - a ≤ (N : ℝ) by linarith [hp.1])
  omega

private theorem carries_straight (hw : WindowRule ρ r C) (hN : 2 * M + 4 ≤ (N : ℝ))
    (hx : |x - (a : ℝ) / 2| ≤ M) (e : Straight ρ (r + N) a b) :
    Carries C (fun z => z + ((b : ℝ) - a) / 2) x := by
  intro p hp t ht he
  have hnear := close_center hN hx ht he
  have parity := e.1
  let k := (b - a) / 2
  have hk : 2 * k = b - a := by dsimp [k]; omega
  have hkr : 2 * (k : ℝ) = (b : ℝ) - a := by exact_mod_cast hk
  have st : Straight ρ r (2 * p.1) (2 * (p.1 + k)) := by
    refine ⟨by omega, ?_⟩
    intro i hi
    have eq := e.2 (2 * p.1 - a + i) (by omega)
    rw [show a + (2 * p.1 - a + i) = 2 * p.1 + i by omega,
        show b + (2 * p.1 - a + i) = 2 * (p.1 + k) + i by omega] at eq
    exact eq
  refine ⟨(p.1 + k, p.2), (hw p (p.1 + k, p.2) (straight_words st p.2)).mp hp, ?_⟩
  intro u
  simp only [chart, Int.cast_add]
  linarith

private theorem carries_reverse (hw : WindowRule ρ r C) (hN : 2 * M + 4 ≤ (N : ℝ))
    (hx : |x - (a : ℝ) / 2| ≤ M) (e : Reversed ρ (r + N) a b) :
    Carries C (fun z => ((b : ℝ) + a) / 2 - z) x := by
  intro p hp t ht he
  have hnear := close_center hN hx ht he
  have parity := e.1
  let k := (b + a) / 2
  have hk : 2 * k = b + a := by dsimp [k]; omega
  have hkr : 2 * (k : ℝ) = (b : ℝ) + a := by exact_mod_cast hk
  have rev : Reversed ρ r (2 * p.1) (2 * (k - p.1)) := by
    refine ⟨by omega, ?_⟩
    intro i hi
    have eq := e.2 (2 * p.1 - a + i) (by omega)
    rw [show a + (2 * p.1 - a + i) = 2 * p.1 + i by omega,
        show b - (2 * p.1 - a + i) = 2 * (k - p.1) - i by omega] at eq
    exact eq
  refine ⟨(k - p.1, !p.2), (hw p (k - p.1, !p.2) (reverse_words rev p.2)).mp hp, ?_⟩
  intro u
  cases hd : p.2 <;> simp [chart, hd] <;> linarith

/-- The doubled radius r + N is sufficient when N covers the tested
neighbourhood and the extra two units on either side of each chart. -/
theorem placed_ruleAt (hw : WindowRule ρ r C) (h : Placed C I₀ f g)
    (hN : 2 * M + 4 ≤ (N : ℝ)) : RuleAt ρ g M (r + N) := by
  intro a b x hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor
  · intro e
    have es : Straight ρ (r + N) b a := ⟨e.1.symm, fun i hi => (e.2 i hi).symm⟩
    have hy : |x + ((b : ℝ) - a) / 2 - (b : ℝ) / 2| ≤ M :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact placed_transport h (carries_straight hw hN hx e)
      (carries_straight hw hN hy es) (by ring)
  · intro e
    have hy : |((b : ℝ) + a) / 2 - x - (b : ℝ) / 2| ≤ M :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact placed_transport h (carries_reverse hw hN hx e)
      (carries_reverse hw hN hy (reverse_swap e)) (by ring)

theorem placed_bound (h : Placed C I₀ f g) (x : ℝ) : |g x - x| ≤ 4 := by
  by_cases hs : x ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hs
    have hu := h.supp.maps ht
    change -2 < t ∧ t < 2 at ht
    change -2 < f t ∧ f t < 2 at hu
    rw [h.inside p hp t ht]
    unfold chart
    split <;> apply abs_le.mpr <;> constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  · rw [h.outside x hs]
    norm_num

theorem placed_rule (hw : WindowRule ρ r C) (h : Placed C I₀ f g) : Rule ρ g := by
  refine ⟨⟨4, by norm_num, placed_bound h⟩, ?_⟩
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M + 4)
  exact ⟨r + N, placed_ruleAt hw h hN.le⟩

variable {H : Subgroup Line} {ι : Type*} {b₀ : ι → Line} {B : Window r × ι → Line}

/-- Apply the line rule to the actual finite family used for localization. -/
theorem generator_rule (fam : GeneratorFamily ρ r H b₀ B) (i : Window r × ι) :
    Rule ρ (B i) := by
  rcases i with ⟨a, j⟩
  have hw : WindowRule ρ r (locations ρ a) := by
    intro p q he
    change (word ρ r (doubled p) = a ↔ word ρ r (doubled q) = a)
    rw [he]
  exact placed_rule hw (fam.placed a j)

theorem generator_witnesses (hρ : QuasiPeriodic ρ) (fam : GeneratorFamily ρ r H b₀ B)
    {u : List ((Window r × ι) × Bool)} (hm : FreeGroup.lift B (FreeGroup.mk u) x ≠ x) :
    ∃ D : ℝ, 0 < D ∧
      Witnesses (signed (fun i : (Window r × ι) × Bool => !i.2) (fun i => B i.1)) u D :=
  free_witnesses hρ (generator_rule fam) hm

#print axioms Rule.eval
#print axioms trajectory_copies
#print axioms signed_witnesses
#print axioms free_witnesses
#print axioms placed_rule
#print axioms generator_witnesses

end
end K2179.Baseline
