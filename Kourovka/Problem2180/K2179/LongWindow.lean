import K2179.Static
import K2179.DyadicPL

/-!
# Dyadic piecewise linear actions on long windows

Conjugate the given map into the central interval by moving the two
endpoints inward one unit at a time. A finer finite partition provides
working space during conjugation. Only the final windows need be disjoint.
-/

namespace K2179.LongWindow

open K2179.Localized K2179.LocalRules K2179.Static
open K2179.Recurrence K2179.Selectors K2179.DyadicPL
open K2179.Insert (Word X put)

noncomputable section

variable {ρ : Labels} {r n : ℕ} {B : Window r × Bool → Line}
variable {C : Set Site} {I U : Set ℝ} {f g : Line}

def moved (k : ℤ) (C : Set Site) : Set Site := shift (-k) ⁻¹' C

def tile (k : ℤ) : Set ℝ := {t | t - k ∈ I₀}

def box (s : ℝ) : Set ℝ := Set.Ioo (-s) s

theorem moved_rule (hw : WindowRule ρ n C) (k : ℤ) :
    WindowRule ρ (2 * k.natAbs + n) (moved k C) := by
  intro p q he
  apply hw (shift (-k) p) (shift (-k) q)
  rw [doubled_shift, doubled_shift]
  exact word_move he (by simp)

theorem moved_separated {k : ℤ} (sep : Separated C I) (sub : tile k ⊆ I) :
    Separated (moved k C) I₀ := by
  intro p hp q hq t ht u hu e
  have hi (v : ℝ) (hv : v ∈ I₀) : v - (↑(-k) : ℝ) ∈ I := by
    apply sub
    change v - (↑(-k) : ℝ) - k ∈ I₀
    simpa using hv
  have he := sep (shift (-k) p) hp (shift (-k) q) hq _ (hi _ ht) _ (hi _ hu)
    (by rw [chart_shift, chart_shift, e])
  simpa only [shift_cancel] using congrArg (shift k) he

theorem translated (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) (sep : Separated C I)
    (k : ℤ) (sub : tile k ⊆ I) (hg : g ∈ H) :
    Localized.translate (-k) g ∈ realized (Subgroup.closure (Set.range B)) C I := by
  obtain ⟨G, hG, h⟩ := mem_realized.mp
    (hB.window (moved_rule hw k) (moved_separated sep sub) hg)
  have e : Localized.translate k (Localized.translate (-k) g) = g := by
    apply OrderIso.ext
    funext x
    change g (x + k + (↑(-k) : ℝ)) - (↑(-k) : ℝ) - k = g x
    simp
  have supp : Supported (tile k) (Localized.translate (-k) g) := by
    intro x hx
    change g (x + (↑(-k) : ℝ)) - (↑(-k) : ℝ) = x
    rw [h.supp _ (by simpa [tile, sub_eq_add_neg] using hx)]
    simp
  have h' : Placed (moved k C) I₀ (Localized.translate k (Localized.translate (-k) g)) G :=
    e.symm ▸ h
  have pl := h'.shifted (fun _ ht => ht) supp
  have back : shift k ⁻¹' moved k C = C := by
    ext p
    change (shift (-k) (shift k p) ∈ C ↔ p ∈ C)
    rw [show shift (-k) (shift k p) = p by simpa using shift_cancel p (-k)]
  rw [back] at pl
  exact ⟨G, hG, pl.enlarge sub sep⟩

theorem translate_global (k : ℤ) (hg : Global g) : Global (Localized.translate k g) := by
  let s : Line := {
    toFun := fun x => x + k
    invFun := fun x => x - k
    left_inv := fun x => by simp
    right_inv := fun x => by simp
    map_rel_iff' := by
      intro x y
      change x + k ≤ y + k ↔ x ≤ y
      simp }
  have hs : Global s := by
    intro a b
    exact PL.affine 0 k (by simp) fun x _ => by change x + k = _; simp
  intro a b
  apply (((hg.comp hs) a b).post 0 (-(k : ℝ)) (by simp)).congr
  intro x _
  change (2 : ℝ)^(0 : ℤ) * g (x + k) + -(k : ℝ) = g (x + k) - k
  simp [sub_eq_add_neg]

theorem move_cylinder {u v : Word} (hu : Rotations.Interior u) (hv : Rotations.Interior v) :
    ∃ f ∈ H, f (position u Split.low) = position v Split.low := by
  obtain ⟨g, hg, he⟩ := Perfect.transitive_E hu hv
  refine ⟨realE ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, ?_⟩
  unfold position
  exact (realF_value (incl ⟨g,hg⟩) _).trans (congrArg (fun x => j (Split.value x)) (he _))

theorem move_pos : ∃ f ∈ H, f 1 = 0 := by
  obtain ⟨g, hg, he⟩ := move_cylinder (u := [true,true,false]) (v := [true,false])
    (by simp [Rotations.Interior]) (by simp [Rotations.Interior])
  norm_num [position, j_apply, put, Split.value_cons] at he
  exact ⟨g, hg, he⟩

theorem move_neg : ∃ f ∈ H, f (-1) = 0 := by
  obtain ⟨g, hg, he⟩ := move_cylinder (u := [false,true]) (v := [true,false])
    (by simp [Rotations.Interior]) (by simp [Rotations.Interior])
  norm_num [position, j_apply, put, Split.value_cons] at he
  exact ⟨g, hg, he⟩

theorem H_supp (hg : g ∈ H) : Supported I₀ g := by
  obtain ⟨z, rfl⟩ := hg
  exact realF_supp (incl z)

theorem conjugate_supp {s t : ℝ} (hf : Supported (box s) f)
    (hl : g (-s) = -t) (hr : g s = t) : Supported (box t) (g * f * g⁻¹) := by
  intro x hx
  have hn : g.symm x ∉ box s := by
    intro h
    have h₁ := g.strictMono h.1
    have h₂ := g.strictMono h.2
    rw [hl, g.apply_symm_apply] at h₁
    rw [hr, g.apply_symm_apply] at h₂
    exact hx ⟨h₁, h₂⟩
  change g (f (g.symm x)) = x
  rw [hf _ hn, g.apply_symm_apply]

theorem H_global (g : Line) (hg : g ∈ H) : Global g := by
  obtain ⟨z, rfl⟩ := hg
  exact realF_global (incl z)

theorem box_mono {s t : ℝ} (h : s ≤ t) : box s ⊆ box t :=
  Set.Ioo_subset_Ioo (neg_le_neg h) h

/-- The right endpoint moves first. The left move fixes its new position
even in the limiting case k = 1, since the small windows are open. -/
theorem squeeze (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) (sep : Separated C I)
    (k : ℤ) (hk : 1 ≤ k) (sub : box (k + 2 : ℝ) ⊆ I) :
    ∃ a ∈ realized (Subgroup.closure (Set.range B)) C I, Global a ∧
      a (-(k + 1 : ℝ)) = -(k : ℝ) ∧ a (k + 1 : ℝ) = (k : ℝ) := by
  obtain ⟨p, hp, ep⟩ := move_pos
  obtain ⟨m, hm, em⟩ := move_neg
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have sp : tile k ⊆ I := by
    intro x hx
    apply sub
    change -2 < x - k ∧ x - k < 2 at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have sm : tile (-k) ⊆ I := by
    intro x hx
    apply sub
    change -2 < x - (↑(-k) : ℝ) ∧ x - (↑(-k) : ℝ) < 2 at hx
    rw [Int.cast_neg] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let P := Localized.translate (-k) p
  let M := Localized.translate k m
  let R := realized (Subgroup.closure (Set.range B)) C I
  have hP : P ∈ R := translated hB hw sep k sp hp
  have hM : M ∈ R := by
    simpa only [neg_neg] using translated hB hw sep (-k) sm hm
  have h₁ : P (-(k + 1 : ℝ)) = -(k + 1 : ℝ) := by
    change p (-(k + 1 : ℝ) + (↑(-k) : ℝ)) - (↑(-k) : ℝ) = _
    rw [Int.cast_neg, H_supp hp]
    · ring
    · intro h
      linarith [h.1]
  have h₂ : M (-(k + 1 : ℝ)) = -(k : ℝ) := by
    change m (-(k + 1 : ℝ) + k) - k = _
    rw [show -(k + 1 : ℝ) + k = -1 by ring, em, zero_sub]
  have h₃ : P (k + 1 : ℝ) = (k : ℝ) := by
    change p ((k + 1 : ℝ) + (↑(-k) : ℝ)) - (↑(-k) : ℝ) = _
    rw [Int.cast_neg, show (k + 1 : ℝ) + -(k : ℝ) = 1 by ring, ep]
    ring
  have h₄ : M k = (k : ℝ) := by
    change m ((k : ℝ) + k) - k = _
    rw [H_supp hm]
    · ring
    · intro h
      linarith [h.2]
  refine ⟨M * P, R.mul_mem hM hP, ?_, ?_, ?_⟩
  · exact (translate_global k (H_global m hm)).mul (translate_global (-k) (H_global p hp))
  · exact (congrArg M h₁).trans h₂
  · exact (congrArg M h₃).trans h₄

/-- With one spare unit at each end, induction needs no further separation. -/
theorem within (hB : GeneratorFamily ρ r H basic B) (hw : WindowRule ρ n C)
    (sep : Separated C I) (N : ℕ) (sub : box (N + 2 : ℝ) ⊆ I)
    (hf : Global f) (sf : Supported (box (N + 1 : ℝ)) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C I := by
  induction N generalizing f with
  | zero =>
    have hi : tile 0 ⊆ I := by
      intro t ht
      apply sub
      simpa [tile, I₀, box] using ht
    have h := translated hB hw sep 0 hi (DyadicPL.mem_H hf (by simpa [box, Supported] using sf))
    have e : Localized.translate (-0) f = f := by
      apply OrderIso.ext
      funext t
      change f (t + (↑(-0 : ℤ) : ℝ)) - (↑(-0 : ℤ) : ℝ) = f t
      simp
    rwa [e] at h
  | succ N ih =>
    let k : ℤ := (N : ℤ) + 1
    have hk : (k : ℝ) = (N : ℝ) + 1 := by simp [k]
    have hi : box (k + 2 : ℝ) ⊆ I := by
      rw [hk]
      simpa only [Nat.cast_succ] using sub
    obtain ⟨a, ha, hpa, hl, hr⟩ := squeeze hB hw sep k (by unfold k; omega) hi
    rw [hk] at hl hr
    rw [Nat.cast_succ] at sf sub
    have hr' := ih (Set.Subset.trans (box_mono (by linarith)) sub)
      ((hpa.mul hf).mul hpa.inv) (conjugate_supp sf hl hr)
    let R := realized (Subgroup.closure (Set.range B)) C I
    have h := R.mul_mem (R.mul_mem (R.inv_mem ha) hr') ha
    rwa [show a⁻¹ * (a * f * a⁻¹) * a = f by group] at h

/-! ## Recovering the requested separation and window -/

theorem atom_rule (hw : WindowRule ρ n C) (a : Window r) :
    WindowRule ρ (r + n) (locations ρ a ∩ C) := by
  intro p q e
  change (word ρ r (doubled p) = a ∧ p ∈ C) ↔ (word ρ r (doubled q) = a ∧ q ∈ C)
  rw [word_shrink e (s := r) (by omega), hw p q (word_shrink e (by omega))]

theorem atom_separated {N : ℕ} (hs : Spaced ρ r (4 * (N + 2))) (a : Window r) :
    Separated (locations ρ a) (box (N + 2 : ℝ)) := by
  intro p hp q hq t ht u hu e
  change -(N + 2 : ℝ) < t ∧ t < N + 2 at ht
  change -(N + 2 : ℝ) < u ∧ u < N + 2 at hu
  have hdist : (p.1 : ℝ) - q.1 < 2 * (N + 2 : ℝ) ∧
      (q.1 : ℝ) - p.1 < 2 * (N + 2 : ℝ) := by
    unfold chart at e
    split_ifs at e <;> constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  have hd : p.1 - q.1 < 2 * (N + 2 : ℤ) ∧ q.1 - p.1 < 2 * (N + 2 : ℤ) := by
    exact_mod_cast hdist
  apply doubled_injective
  apply hs _ _ (Eq.trans hp (Eq.symm hq))
  change (2 * p.1 - 2 * q.1).natAbs ≤ 4 * (N + 2)
  omega

theorem rewindow {Γ : Subgroup Line} (h : f ∈ realized Γ C U)
    (sf : Supported I f) (sep : Separated C I) : f ∈ realized Γ C I := by
  obtain ⟨g, hg, pl⟩ := mem_realized.mp h
  have small : Supported (U ∩ I) f := by
    intro x hx
    by_cases h : x ∈ U
    · exact sf _ (fun hi => hx ⟨h, hi⟩)
    · exact pl.supp _ h
  exact ⟨g, hg, (pl.shrink Set.inter_subset_left small).enlarge Set.inter_subset_right sep⟩

theorem join_atoms {Γ : Subgroup Line} (sep : Separated C I)
    (pieces : ∀ a : Window r, f ∈ realized Γ (locations ρ a ∩ C) I) :
    f ∈ realized Γ C I := by
  have hs (a : Window r) : Subgroup.closure ({f} : Set Line) ≤
      realized Γ (locations ρ a ∩ C) I := by
    rw [Subgroup.closure_le, Set.singleton_subset_iff]
    exact pieces a
  exact realized_by_atoms sep hs (Subgroup.subset_closure (Set.mem_singleton f))

/-- Supported maps can use a larger auxiliary box, even when the requested
interval abuts its neighbour. Products over atoms are taken after returning
to the requested interval. -/
theorem localize (hρ : QuasiPeriodic ρ) (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) (sep : Separated C I)
    (hf : Global f) (sf : Supported I f)
    (N : ℕ) (sN : Supported (box (N + 1 : ℝ)) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C I := by
  obtain ⟨s, _, _, hs⟩ := basic_partition hρ (4 * (N + 2))
  apply join_atoms (ρ := ρ) (r := s) sep
  intro a
  have sep' : Separated (locations ρ a ∩ C) (box (N + 2 : ℝ)) :=
    (atom_separated hs a).mono Set.inter_subset_left
  exact rewindow (within hB (atom_rule hw a) sep' N Set.Subset.rfl hf sN)
    sf (sep.mono Set.inter_subset_right)

theorem bounded (hρ : QuasiPeriodic ρ) (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) (sep : Separated C I)
    (hf : Global f) (sf : Supported I f) {a b : ℝ} (bd : Supported (Set.Icc a b) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C I := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-a) b)
  apply localize hρ hB hw sep hf sf N
  intro x hx
  apply bd
  intro h
  exact hx ⟨by linarith [h.1, le_max_left (-a) b], by linarith [h.2, le_max_right (-a) b]⟩

theorem on_interval (hρ : QuasiPeriodic ρ) (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) {a b : ℝ} (sep : Separated C (Set.Ioo a b))
    (hf : Global f) (sf : Supported (Set.Ioo a b) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C (Set.Ioo a b) :=
  bounded hρ hB hw sep hf sf (a := a) (b := b)
    (fun x hx => sf x (fun h => hx ⟨h.1.le, h.2.le⟩))

theorem on_dyadic (hρ : QuasiPeriodic ρ) (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) {a b : ℝ} (ha : a ∈ Charts.dyad) (hb : b ∈ Charts.dyad)
    (hab : a ≤ b) (sep : Separated C (Set.Ioo a b))
    (hf : PL f a b) (sf : Supported (Set.Ioo a b) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C (Set.Ioo a b) :=
  on_interval hρ hB hw sep (hf.extend_fixed hab ha hb
    (fun x hx => sf x (fun h => (not_lt_of_ge hx) h.1))
    (fun x hx => sf x (fun h => (not_lt_of_ge hx) h.2))) sf

theorem on_closed (hρ : QuasiPeriodic ρ) (hB : GeneratorFamily ρ r H basic B)
    (hw : WindowRule ρ n C) {a b : ℝ} (sep : Separated C (Set.Icc a b))
    (hf : Global f) (sf : Supported (Set.Icc a b) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) C (Set.Icc a b) :=
  bounded hρ hB hw sep hf sf sf

/-- Start a chart at the first endpoint in the orientation chosen by the
midpoint sign. The predicate A is evaluated at the midpoint. -/
def anchors (ρ : Labels) (Q : ℤ → Prop) (d : ℤ) (A : Window n → Prop) : Set Site :=
  {p | Parent ρ Q ((doubled p).slide d) d ∧ A (word ρ n ((doubled p).slide d))}

theorem on_anchors (hρ : QuasiPeriodic ρ) (hB : GeneratorFamily ρ r H basic B)
    (hr : 1 ≤ r) {Q : ℤ → Prop} {s : ℕ} (hq : Cuts ρ Q s)
    (d : ℤ) (A : Window n → Prop) {a b : ℝ}
    (sep : Separated (anchors ρ Q d A) (Set.Ioo a b))
    (hf : Global f) (sf : Supported (Set.Ioo a b) f) :
    f ∈ realized (Subgroup.closure (Set.range B)) (anchors ρ Q d A) (Set.Ioo a b) := by
  apply join_atoms (ρ := ρ) (r := r) sep
  intro u
  obtain ⟨T, ht, he⟩ := anchor_selector hq hr u d A
  obtain ⟨m, hm⟩ := ht.depends
  have hw : WindowRule ρ m (locations ρ u ∩ anchors ρ Q d A) := by
    intro p q e
    exact (he (doubled p)).symm.trans
      ((hm ρ ρ (doubled p) (doubled q) e).trans (he (doubled q)))
  exact on_interval hρ hB hw (sep.mono Set.inter_subset_right) hf sf

/-- The two rotations on each fixed atom suffice for all bounded intervals,
all separated finite-window selections and all supported dyadic PL maps. -/
theorem all_intervals :
    ∃ r : ℕ, 1 ≤ r ∧ Spaced ternary r 10 ∧ ∃ B : Window r × Bool → Line,
      GeneratorFamily ternary r H basic B ∧ B (marked ternary r) ≠ 1 ∧
      ∀ {n C}, WindowRule ternary n C → ∀ {a b : ℝ}, Separated C (Set.Ioo a b) →
        ∀ f : Line, Global f → Supported (Set.Ioo a b) f →
          ∃ g ∈ Subgroup.closure (Set.range B), Placed C (Set.Ioo a b) f g := by
  obtain ⟨r, hr, hs, B, hB⟩ := static_generators ternary_quasiPeriodic
  refine ⟨r, hr, hs, B, hB, generator_ne_one hB, ?_⟩
  intro n C hw a b sep f hf sf
  exact mem_realized.mp (on_interval ternary_quasiPeriodic hB hw sep hf sf)

#print axioms translated
#print axioms squeeze
#print axioms within
#print axioms bounded
#print axioms on_dyadic
#print axioms on_anchors
#print axioms all_intervals

end
end K2179.LongWindow
