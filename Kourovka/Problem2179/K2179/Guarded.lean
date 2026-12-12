import K2179.Selectors

/-!
# Equivariant choice of two guarded child tiles

The basic occurrences of K2179.Selectors are used at the midpoints of tiles.
The selected data are offsets and radii in the oriented coordinates of the
parent, identical for every occurrence of its finite type. All distances
are still measured on the doubled grid.
-/

namespace K2179.Selectors

open K2179.Recurrence

variable {ρ : Labels} {p q : Occ} {r s n k M : ℕ} {d D i : ℤ}
variable {P Q : ℤ → Prop}

def Occ.slide (p : Occ) (i : ℤ) : Occ := ⟨p.atOffset i, p.pos⟩

theorem sign_slide (ρ : Labels) (p : Occ) (i j : ℤ) :
    sign ρ (p.slide i) j = sign ρ p (i + j) := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [sign, Occ.slide, Occ.atOffset, add_assoc, sub_sub]

theorem word_slide (he : word ρ r p = word ρ r q) (h : i.natAbs + s ≤ r) :
    word ρ s (p.slide i) = word ρ s (q.slide i) := by
  obtain ⟨hp, hh⟩ := word_eq.mp he
  refine word_eq.mpr ⟨?_, ?_⟩
  · change p.atOffset i % 2 = q.atOffset i % 2
    unfold Occ.atOffset
    split_ifs <;> omega
  intro j hj
  rw [sign_slide, sign_slide]
  exact hh _ (by omega)

theorem sign_agrees (ρ : Labels) (p : Occ) (i : ℤ) :
    sign ρ p i = true ↔ ρ (p.atOffset i) = p.pos := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [sign, Occ.atOffset]

theorem sign_center (ρ : Labels) (p : Occ) :
    sign ρ p 0 = true ↔ ρ p.site = p.pos := by
  rw [sign_agrees]
  simp [Occ.atOffset]

/-- A child in the given orientation, with relative centre i and half-width d. -/
def Child (ρ : Labels) (P : ℤ → Prop) (p : Occ) (i d : ℤ) : Prop :=
  Next P (p.atOffset i - d) (p.atOffset i + d) ∧ sign ρ p i = true

/-- Ordered left-to-right in the parent coordinate, even when that coordinate
decreases on the physical line. -/
structure Plan where
  u : ℤ
  du : ℤ
  v : ℤ
  dv : ℤ
  deriving DecidableEq

def Fits (ρ : Labels) (P : ℤ → Prop) (D : ℤ) (p : Occ) (d : ℤ) (w : Plan) : Prop :=
  Child ρ P p w.u w.du ∧ Child ρ P p w.v w.dv ∧
  -d + D < w.u - w.du ∧ w.u + w.du + D < w.v - w.dv ∧ w.v + w.dv + D < d

/-- The midpoint sign fixes the unique permitted orientation. -/
def Parent (ρ : Labels) (Q : ℤ → Prop) (p : Occ) (d : ℤ) : Prop :=
  ρ p.site = p.pos ∧ Next Q (p.site - d) (p.site + d)

/-- The physically left child is the second child of a negatively oriented
parent. Reversal exchanges the two centres, leaving their radii unchanged. -/
theorem plan_of_pair (ha : AlignedPair ρ P p.pos D (p.site - d) (p.site + d)) :
    ∃ w, Fits ρ P D p d w := by
  obtain ⟨u, a, v, b, hu, hv, hsu, hsv, h₁, h₂, h₃⟩ := ha
  by_cases hp : p.pos = true
  · have eu : p.atOffset (u - p.site) = u := by simp [Occ.atOffset, hp]
    have ev : p.atOffset (v - p.site) = v := by simp [Occ.atOffset, hp]
    refine ⟨⟨u - p.site, a, v - p.site, b⟩, ?_⟩
    change Child ρ P p (u - p.site) a ∧ Child ρ P p (v - p.site) b ∧
      -d + D < u - p.site - a ∧ u - p.site + a + D < v - p.site - b ∧
      v - p.site + b + D < d
    unfold Child
    rw [sign_agrees, sign_agrees, eu, ev]
    exact ⟨⟨hu, hsu⟩, ⟨hv, hsv⟩, by omega, by omega, by omega⟩
  · have eu : p.atOffset (p.site - u) = u := by simp [Occ.atOffset, hp]
    have ev : p.atOffset (p.site - v) = v := by simp [Occ.atOffset, hp]
    refine ⟨⟨p.site - v, b, p.site - u, a⟩, ?_⟩
    change Child ρ P p (p.site - v) b ∧ Child ρ P p (p.site - u) a ∧
      -d + D < p.site - v - b ∧ p.site - v + b + D < p.site - u - a ∧
      p.site - u + a + D < d
    unfold Child
    rw [sign_agrees, sign_agrees, eu, ev]
    exact ⟨⟨hv, hsv⟩, ⟨hu, hsu⟩, by omega, by omega, by omega⟩

private theorem next_radius_unique {m d e : ℤ} (hd : Next P (m - d) (m + d))
    (he : Next P (m - e) (m + e)) : d = e := by
  have h₁ := hd.2.2.1
  have h₂ := he.2.2.1
  rcases lt_trichotomy d e with h | h | h
  · exact (he.2.2.2 (m - d) (by omega) (by omega) hd.1).elim
  · exact h
  · exact (hd.2.2.2 (m - e) (by omega) (by omega) he.1).elim

theorem Child.transfer (hc : Child ρ P p i d) (hP : Cuts ρ P r)
    (hk : ∀ m e : ℤ, Next P (m - e) (m + e) → e.natAbs ≤ k)
    (he : word ρ n p = word ρ n q) (hi : i.natAbs + (r + k) ≤ n) :
    Child ρ P q i d := by
  have hw := word_same (word_slide he hi)
  have hs := (word_eq.mp he).2 i (by omega)
  exact ⟨hP.rule.transfer_tile hw hc.1 (hk _ _ hc.1), hs.symm.trans hc.2⟩

/-- Within one sufficiently fine finite type a plan valid at one parent works
at every other occurrence. The guard is measured from the endpoints. -/
theorem Fits.transfer {w : Plan} (hf : Fits ρ P D p d w) (hD : 0 ≤ D)
    (hP : Cuts ρ P r)
    (hk : ∀ m e : ℤ, Next P (m - e) (m + e) → e.natAbs ≤ k)
    (hd : d.natAbs ≤ M) (he : word ρ n p = word ρ n q) (hn : M + (r + k) ≤ n) :
    Fits ρ P D q d w := by
  obtain ⟨hu, hv, h₁, h₂, h₃⟩ := hf
  have ha := hu.1.2.2.1
  have hb := hv.1.2.2.1
  exact ⟨hu.transfer hP hk he (by omega), hv.transfer hP hk he (by omega), h₁, h₂, h₃⟩

/-- One finite table of relative positions, indexed by the oriented parent word.
The alphabet is finite independently of the number of occurrences. -/
theorem choose_plans (hP : Cuts ρ P r) (hQ : Cuts ρ Q s) (hD : 0 ≤ D)
    (ha : ∀ x y, Next Q x y → AlignedPair ρ P (ρ ((x + y) / 2)) D x y) :
    ∃ n : ℕ, Finite (Window n) ∧ ∃ f : Window n → Plan,
      ∀ p d, Parent ρ Q p d → Fits ρ P D p d (f (word ρ n p)) := by
  classical
  obtain ⟨k, hk⟩ := hP.frequent.radius_bound
  obtain ⟨M, hM⟩ := hQ.frequent.radius_bound
  let n := M + (r + k) + s
  have hn : M + (r + k) ≤ n := by dsimp [n]; omega
  have hn' : s + M ≤ n := by dsimp [n]; omega
  have chooseOne : ∀ w : Window n, ∃ plan : Plan, ∀ p d, Parent ρ Q p d →
      word ρ n p = w → Fits ρ P D p d plan := by
    intro w
    by_cases h : ∃ p d, Parent ρ Q p d ∧ word ρ n p = w
    · obtain ⟨p, d, hp, hw⟩ := h
      have hpair := ha _ _ hp.2
      rw [show (p.site - d + (p.site + d)) / 2 = p.site by omega, hp.1] at hpair
      obtain ⟨plan, hf⟩ := plan_of_pair (p := p) (d := d) hpair
      refine ⟨plan, ?_⟩
      intro q e hq he
      have eq := hw.trans he.symm
      have hm := word_same (word_shrink eq hn')
      have hd := hM _ _ hp.2
      have ht := hQ.rule.transfer_tile hm hp.2 hd
      have hde := next_radius_unique ht hq.2
      subst e
      exact hf.transfer hD hP hk hd eq hn
    · refine ⟨⟨0, 0, 0, 0⟩, ?_⟩
      intro p d hp hw
      exact (h ⟨p, d, hp, hw⟩).elim
  choose f hf using chooseOne
  exact ⟨n, inferInstance, f, fun p d hp => hf _ p d hp rfl⟩

theorem guarded_coarsening (hP : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (D : ℤ) (hD : 0 ≤ D) :
    ∃ Q : ℤ → Prop, ∃ s : ℕ, Cuts ρ Q s ∧ (∀ t, Q t → P t) ∧
      ∃ n : ℕ, Finite (Window n) ∧ ∃ f : Window n → Plan,
        ∀ p d, Parent ρ Q p d → Fits ρ P D p d (f (word ρ n p)) := by
  obtain ⟨Q, s, hQ, sub, ha⟩ := hP.coarsen_aligned hρ D hD
  exact ⟨Q, s, hQ, sub, choose_plans hP hQ hD ha⟩

/-- Restrict to actual parent occurrences accepted by a finite table. The table
can test any chosen plan or position. The result is a derived subselector. -/
theorem parent_selector (hQ : Cuts ρ Q s) (hr : 1 ≤ r) (a : Window r)
    (A : Window n → Prop) :
    ∃ T : Rule, Derivable r a T ∧ ∀ p, T ρ p ↔
      word ρ r p = a ∧ (∃ d, Parent ρ Q p d) ∧ A (word ρ n p) := by
  obtain ⟨j, hj⟩ := hQ.midpoint_rule
  let C : Occ → Prop := fun p =>
    word ρ r p = a ∧ (∃ d, Parent ρ Q p d) ∧ A (word ρ n p)
  refine synthesize_on (n := j + r + n) hr C ?_ (fun _ hp => hp.1)
  intro p q he
  have er := word_shrink he (s := r) (by omega)
  have en := word_shrink he (s := n) (by omega)
  have hm := hj _ _ (word_same (word_shrink he (s := j) (by omega)))
  have h0 := (word_eq.mp he).2 0 (by simp)
  have hs : ρ p.site = p.pos ↔ ρ q.site = q.pos := by
    rw [← sign_center, ← sign_center, h0]
  have hp : (∃ d, Parent ρ Q p d) ↔ ∃ d, Parent ρ Q q d := by
    constructor
    · rintro ⟨d, hb, hd⟩
      obtain ⟨e, he'⟩ := hm.mp ⟨d, hd⟩
      exact ⟨e, hs.mp hb, he'⟩
    · rintro ⟨d, hb, hd⟩
      obtain ⟨e, he'⟩ := hm.mpr ⟨d, hd⟩
      exact ⟨e, hs.mpr hb, he'⟩
  unfold C
  rw [er, en, hp]

/-- The initial endpoint is an integer site even if the midpoint is not. -/
theorem even_anchor (hQ : Cuts ρ Q s) (hp : Parent ρ Q (p.slide d) d) :
    p.site % 2 = 0 := by
  rcases p with ⟨x, b⟩
  cases b
  · simpa [Occ.slide, Occ.atOffset] using hQ.even _ hp.2.2.1
  · simpa [Occ.slide, Occ.atOffset] using hQ.even _ hp.2.1

/-- Every actual parent is reached by moving its half-width in the indicated
direction from an integer chart centre. -/
theorem Parent.anchor (hp : Parent ρ Q p d) (hQ : Cuts ρ Q s) :
    ∃ z : ℤ, (Occ.mk (2 * z) p.pos).slide d = p := by
  let b := p.slide (-d)
  have hb : b.slide d = p := by
    dsimp [b]
    rcases p with ⟨x, c⟩
    cases c <;> simp [Occ.slide, Occ.atOffset]
  have ha : b.site % 2 = 0 := even_anchor hQ (p := b) (d := d) (by rwa [hb])
  refine ⟨b.site / 2, ?_⟩
  change (Occ.mk (2 * (b.site / 2)) b.pos).slide d = p
  rw [show 2 * (b.site / 2) = b.site by omega]
  exact hb

/-- Test a fixed tile width and a finite table from the oriented initial
endpoint. This uses the integer chart centres of the localization argument.
The predicate A may in particular require that the chosen plan is a given pair. -/
theorem anchor_selector (hQ : Cuts ρ Q s) (hr : 1 ≤ r) (a : Window r)
    (d : ℤ) (A : Window n → Prop) :
    ∃ T : Rule, Derivable r a T ∧ ∀ p, T ρ p ↔
      word ρ r p = a ∧ Parent ρ Q (p.slide d) d ∧ A (word ρ n (p.slide d)) := by
  let C : Occ → Prop := fun p =>
    word ρ r p = a ∧ Parent ρ Q (p.slide d) d ∧ A (word ρ n (p.slide d))
  let m := r + n + s + 2 * d.natAbs
  refine synthesize_on (n := m) hr C ?_ (fun _ hp => hp.1)
  intro p q he
  have er := word_shrink he (s := r) (by dsimp [m]; omega)
  have en := word_slide he (i := d) (s := n) (by dsimp [m]; omega)
  have es := word_slide he (i := d) (s := s + d.natAbs) (by dsimp [m]; omega)
  have em := word_same es
  have h0 := (word_eq.mp es).2 0 (by simp)
  have hs : ρ (p.slide d).site = (p.slide d).pos ↔
      ρ (q.slide d).site = (q.slide d).pos := by
    rw [← sign_center, ← sign_center, h0]
  have hp : Parent ρ Q (p.slide d) d ↔ Parent ρ Q (q.slide d) d := by
    exact ⟨fun h => ⟨hs.mp h.1, hQ.rule.transfer_tile em h.2 le_rfl⟩,
           fun h => ⟨hs.mpr h.1, hQ.rule.transfer_tile em.symm h.2 le_rfl⟩⟩
  unfold C
  rw [er, en, hp]


#print axioms plan_of_pair
#print axioms Fits.transfer
#print axioms choose_plans
#print axioms guarded_coarsening
#print axioms parent_selector
#print axioms Parent.anchor
#print axioms anchor_selector

end K2179.Selectors
