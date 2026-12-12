import K2179.Split

/-!
# Lifting real unit maps and extending by the identity

A real order automorphism preserving the dyadic subring in both directions
lifts uniquely by preserving the side of a split point. The two order
inequalities alone force continuity for the lifted pair.
-/

namespace K2179.Split

open K2179.Insert K2179.Charts

noncomputable section

variable {x y : X} {f g : Pair}

/-- A strict comparison remains strict when the smaller input is perturbed
inside a sufficiently small cylinder. -/
theorem stable_left (h : Earlier x y) :
    ∃ m, ∀ z, Agree m x z → Earlier z y := by
  obtain ⟨i, he, hx, hy⟩ := h
  exact ⟨i + 1, fun z hz => ⟨i, fun j hj => (hz j (by omega)).symm.trans (he j hj),
    (hz i (Nat.lt_succ_self _)).symm.trans hx, hy⟩⟩

theorem stable_right (h : Earlier x y) :
    ∃ m, ∀ z, Agree m y z → Earlier x z := by
  obtain ⟨i, he, hx, hy⟩ := h
  exact ⟨i + 1, fun z hz => ⟨i, fun j hj => (he j hj).trans (hz j (by omega)), hx,
    (hz i (Nat.lt_succ_self _)).symm.trans hy⟩⟩

theorem take_prefix (x : X) (n : ℕ) :
    ∃ (u : Word) (a : Bool) (s : X), u.length = n ∧ x = put u (cons a s) := by
  induction n generalizing x with
  | zero => exact ⟨[], x 0, tail x, rfl, (eta x).symm⟩
  | succ n ih =>
    obtain ⟨u, a, s, hu, he⟩ := ih (tail x)
    exact ⟨x 0 :: u, a, s, by rw [List.length_cons, hu], by rw [put, ← he, eta]⟩

theorem lt_right_half (x : X) (h : Earlier x (cons true low)) : x 0 = false := by
  rcases (earlier_cons (x 0) true (tail x) low).mp (by rwa [eta]) with h | h
  · exact h.1
  · exfalso
    linarith [(earlier_bounds h.2).2.2, value_low]

theorem gt_left_half (x : X) (h : Earlier (cons false high) x) : x 0 = true := by
  rcases (earlier_cons false (x 0) high (tail x)).mp (by rwa [eta]) with h | h
  · exact h.2
  · exfalso
    linarith [(earlier_bounds h.2).2.1, value_high]

/-- Once the first n bits agree, one strict order inequality protects the next bit. -/
theorem separator (x : X) (n : ℕ) :
    (∃ z, Earlier x z ∧ ∀ y, Agree n x y → Earlier y z → Agree (n + 1) x y) ∨
    (∃ z, Earlier z x ∧ ∀ y, Agree n x y → Earlier z y → Agree (n + 1) x y) := by
  obtain ⟨u, a, s, rfl, rfl⟩ := take_prefix x n
  cases a
  · left
    refine ⟨put u (cons true low), (earlier_put ..).mpr
      ((earlier_cons ..).mpr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro y hy he
    obtain ⟨t, rfl, _⟩ := same_head (u := u) (x := cons false s) (y := y) (n := 0)
      (by simpa using hy)
    have ht := lt_right_half t ((earlier_put ..).mp he)
    have h : Agree 1 (cons false s) t := by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ht.symm
    rw [Nat.add_comm]
    exact h.put_left u
  · right
    refine ⟨put u (cons false high), (earlier_put ..).mpr
      ((earlier_cons ..).mpr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro y hy he
    obtain ⟨t, rfl, _⟩ := same_head (u := u) (x := cons true s) (y := y) (n := 0)
      (by simpa using hy)
    have ht := gt_left_half t ((earlier_put ..).mp he)
    have h : Agree 1 (cons true s) t := by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ht.symm
    rw [Nat.add_comm]
    exact h.put_left u

theorem valid_of_order (undo : ∀ b x, f (!b) (f b x) = x)
    (inc : ∀ b x y, Earlier x y → Earlier (f b x) (f b y)) : Valid f := by
  refine ⟨undo, ?_, inc⟩
  intro b x n
  have cancel (z : X) : f b (f (!b) z) = z := by
    simpa only [Bool.not_not] using undo (!b) z
  induction n with
  | zero => exact ⟨0, fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    rcases separator (f b x) n with ⟨z, hz, hs⟩ | ⟨z, hz, hs⟩
    · have hh := inc (!b) _ _ hz
      rw [undo b] at hh
      obtain ⟨k, hk⟩ := stable_left hh
      refine ⟨max m k, fun y hy => hs _ (hm y (hy.weaken (le_max_left ..))) ?_⟩
      have h := inc b _ _ (hk y (hy.weaken (le_max_right ..)))
      rwa [cancel] at h
    · have hh := inc (!b) _ _ hz
      rw [undo b] at hh
      obtain ⟨k, hk⟩ := stable_right hh
      refine ⟨max m k, fun y hy => hs _ (hm y (hy.weaken (le_max_left ..))) ?_⟩
      have h := inc b _ _ (hk y (hy.weaken (le_max_right ..)))
      rwa [cancel] at h

/-! ## An address is determined by its point and its side -/

def LeftAddress (x : X) : Prop := ∃ y, Earlier x y ∧ value x = value y

theorem not_left (h : Earlier x y) (e : value x = value y) : ¬ LeftAddress y := by
  rintro ⟨z, hz, he⟩
  exact no_middle (earlier_trans h hz) (e.trans he) h hz

theorem address_ext (e : project x = project y) (tag : LeftAddress x ↔ LeftAddress y) :
    x = y := by
  by_contra hn
  rcases earlier_total hn with h | h
  · exact not_left h (project_eq.mp e) (tag.mp ⟨y, h, project_eq.mp e⟩)
  · exact not_left h (project_eq.mp e.symm) (tag.mpr ⟨x, h, project_eq.mp e.symm⟩)

theorem earlier_iff :
    Earlier x y ↔ project x < project y ∨
      (project x = project y ∧ LeftAddress x ∧ ¬ LeftAddress y) := by
  constructor
  · intro h
    rcases (earlier_bounds h).1.eq_or_lt with he | hl
    · exact Or.inr ⟨project_eq.mpr he, ⟨y, h, he⟩, not_left h he⟩
    · exact Or.inl hl
  · rintro (h | ⟨he, hx, hy⟩)
    · exact earlier_of_lt h
    have hn : x ≠ y := fun e => hy (e ▸ hx)
    exact (earlier_total hn).resolve_right (fun h => hy ⟨x, h, project_eq.mp he.symm⟩)

theorem right_address (t : unitInterval) : ∃ x, project x = t ∧ ¬ LeftAddress x := by
  obtain ⟨x, rfl⟩ := project_onto t
  by_cases h : LeftAddress x
  · obtain ⟨y, hy, he⟩ := h
    exact ⟨y, project_eq.mpr he.symm, not_left hy he⟩
  · exact ⟨x, rfl, h⟩

theorem left_address {t : unitInterval} (h₀ : 0 < t) (h₁ : t < 1) (hd : (t : ℝ) ∈ dyad) :
    ∃ x, project x = t ∧ LeftAddress x := by
  obtain ⟨x, rfl⟩ := project_onto t
  have l : 0 < value x := h₀
  have r : value x < 1 := h₁
  rcases (dyadic_iff x).mp hd with h | h | ⟨y, hn, he⟩
  · rw [h, value_low] at l
    exact (lt_irrefl _ l).elim
  · rw [h, value_high] at r
    exact (lt_irrefl _ r).elim
  rcases earlier_total hn with h | h
  · exact ⟨x, rfl, y, h, he⟩
  · exact ⟨y, project_eq.mpr he.symm, x, h, he.symm⟩

abbrev UnitIso := unitInterval ≃o unitInterval

def Keeps (e : UnitIso) : Prop := ∀ t, (e t : ℝ) ∈ dyad ↔ (t : ℝ) ∈ dyad

variable {e : UnitIso}

theorem Keeps.symm (h : Keeps e) : Keeps e.symm := by
  intro t
  simpa only [e.apply_symm_apply] using (h (e.symm t)).symm

theorem lift_exists (h : Keeps e) (x : X) :
    ∃ y, project y = e (project x) ∧ (LeftAddress y ↔ LeftAddress x) := by
  by_cases left : LeftAddress x
  · obtain ⟨z, hz, he⟩ := left
    have dl := (earlier_bounds hz).2.2
    have dr := (earlier_bounds hz).2.1
    have he₀ : e 0 = 0 := e.map_bot
    have he₁ : e 1 = 1 := e.map_top
    have l : 0 < e (project x) := by
      rw [← he₀]
      exact e.strictMono (show 0 < value x by linarith)
    have r : e (project x) < 1 := by
      rw [← he₁]
      exact e.strictMono dr
    obtain ⟨y, hy, tag⟩ := left_address l r ((h _).mpr (pair_dyadic hz he))
    exact ⟨y, hy, iff_of_true tag ⟨z, hz, he⟩⟩
  · obtain ⟨y, hy, tag⟩ := right_address (e (project x))
    exact ⟨y, hy, iff_of_false tag left⟩

def liftPoint (h : Keeps e) (x : X) : X := Classical.choose (lift_exists h x)

@[simp] theorem project_liftPoint (h : Keeps e) (x : X) :
    project (liftPoint h x) = e (project x) := (Classical.choose_spec (lift_exists h x)).1

@[simp] theorem tag_liftPoint (h : Keeps e) (x : X) :
    LeftAddress (liftPoint h x) ↔ LeftAddress x := (Classical.choose_spec (lift_exists h x)).2

theorem liftPoint_inc (h : Keeps e) (x y : X) (he : Earlier x y) :
    Earlier (liftPoint h x) (liftPoint h y) := by
  rw [earlier_iff] at he ⊢
  simpa only [project_liftPoint, tag_liftPoint, e.lt_iff_lt, e.apply_eq_iff_eq] using he

theorem liftPoint_undo (h : Keeps e) (x : X) : liftPoint h.symm (liftPoint h x) = x :=
  address_ext (by simp) (by simp)

def lift (h : Keeps e) : Pair
  | false => liftPoint h
  | true => liftPoint h.symm

theorem lift_valid (h : Keeps e) : Valid (lift h) := by
  apply valid_of_order
  · rintro (_ | _) x
    · exact liftPoint_undo h x
    · exact liftPoint_undo h.symm x
  · rintro (_ | _)
    · exact liftPoint_inc h
    · exact liftPoint_inc h.symm

@[simp] theorem descend_lift (h : Keeps e) : descend (lift_valid h) = e := by
  apply OrderIso.ext
  funext t
  obtain ⟨x, rfl⟩ := project_onto t
  rw [descend_project]
  exact project_liftPoint h x

@[simp] theorem lift_descend (hf : Valid f) : lift (e := descend hf) (descend_preserves hf) = f :=
  descend_injective (lift_valid _) hf (descend_lift _)

#print axioms valid_of_order
#print axioms descend_lift
#print axioms lift_descend

end

end K2179.Split
