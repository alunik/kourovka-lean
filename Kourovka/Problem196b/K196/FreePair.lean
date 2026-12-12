import K196.Basic
import K196.Pushout
import Mathlib.Algebra.Group.Conj

/-!
# Free substitutions in a normal subgroup of a proper amalgam

An element outside the edge gives an even alternating product in the normal
subgroup. Its conjugates supply independent substitutions for any reduced
word, even after replacing them by arbitrary positive powers.
-/

namespace K196
namespace FreePair

variable {G : Type*} [Group G] {A : Bool → Subgroup G}
variable {i j k : Bool} {a b c x y z : G}

def Syll (A : Bool → Subgroup G) (i : Bool) (x : G) : Prop :=
  x ∈ A i ∧ x ∉ A (!i)

lemma Syll.inv (hx : Syll A i x) : Syll A i x⁻¹ :=
  ⟨(A i).inv_mem hx.1, fun h => hx.2 (by simpa using (A (!i)).inv_mem h)⟩

/-- An alternating string, indexed by its first side and the next available side. -/
inductive Strand (A : Bool → Subgroup G) : Bool → Bool → G → Prop
  | nil (i : Bool) : Strand A i i 1
  | cons {i j : Bool} {x y : G} (hx : Syll A i x) (hy : Strand A (!i) j y) :
      Strand A i j (x * y)

namespace Strand

lemma single (hx : Syll A i x) : Strand A i (!i) x := by
  simpa only [mul_one] using cons hx (nil (!i))

lemma mul (hx : Strand A i j x) (hy : Strand A j k y) : Strand A i k (x * y) := by
  induction hx with
  | nil => simpa only [one_mul] using hy
  | cons ha _ ih =>
    rw [mul_assoc]
    exact cons ha (ih hy)

lemma inv (hx : Strand A i j x) : Strand A (!j) (!i) x⁻¹ := by
  induction hx with
  | nil d => rw [inv_one]; exact nil (!d)
  | cons ha _ ih =>
    rw [mul_inv_rev]
    rw [Bool.not_not] at ih
    exact ih.mul (single ha.inv)

lemma of_reduced {w : List G} (hw : Reduced A i w) : ∃ j, Strand A i j w.prod := by
  induction w generalizing i with
  | nil => exact ⟨i, nil i⟩
  | cons a w ih =>
    obtain ⟨ha, ha', ht⟩ := hw
    obtain ⟨j, hj⟩ := ih ht
    exact ⟨j, by rw [List.prod_cons]; exact cons ⟨ha, ha'⟩ hj⟩

lemma to_reduced (hx : Strand A i j x) : ∃ w : List G, Reduced A i w ∧ x = w.prod := by
  induction hx with
  | nil => exact ⟨[], trivial, rfl⟩
  | @cons _ _ a _ ha _ ih =>
    obtain ⟨w, hw, he⟩ := ih
    exact ⟨a :: w, ⟨ha.1, ha.2, hw⟩, by rw [he, List.prod_cons]⟩

lemma first (hx : Strand A i j x) :
    (i = j ∧ x = 1) ∨ ∃ a y, Syll A i a ∧ Strand A (!i) j y ∧ x = a * y := by
  cases hx with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons ha hy => exact Or.inr ⟨_, _, ha, hy, rfl⟩

lemma ne_one (hA : ProperAmalgam A) (ha : Syll A i a) (hx : Strand A (!i) j x) :
    a * x ≠ 1 := by
  obtain ⟨w, hw, rfl⟩ := hx.to_reduced
  simpa only [List.prod_cons] using hA.normalForm i (a :: w) (List.cons_ne_nil _ _)
    ⟨ha.1, ha.2, hw⟩

end Strand

lemma other_side (h : j ≠ i) : j = !i := by
  cases i <;> cases j <;> simp_all

/-- An even alternating product in the normal subgroup, starting on a chosen side. -/
lemma even_word (hA : ProperAmalgam A) (N : Subgroup G) [hN : N.Normal]
    (hn : ¬ N ≤ edge A) (i : Bool) : ∃ u ∈ N, u ≠ 1 ∧ Strand A i i u := by
  obtain ⟨x, hx, he⟩ : ∃ x ∈ N, x ∉ edge A := by
    by_contra h
    exact hn fun x hx => Classical.byContradiction fun he => h ⟨x, hx, he⟩
  have hx1 : x ≠ 1 := fun h => he (h.symm ▸ (edge A).one_mem)
  have hg : x ∈ A true ⊔ A false := by rw [hA.generate]; exact Subgroup.mem_top x
  rcases Pushout.form_of_mem_sup A hg with hall | ⟨k, w, _, hw, rfl⟩
  · exact (he ⟨hall true, hall false⟩).elim
  obtain ⟨j, hj⟩ := Strand.of_reduced hw
  have hcy : ∃ u ∈ N, u ≠ 1 ∧ Strand A k k u := by
    by_cases hjk : j = k
    · subst j
      exact ⟨_, hx, hx1, hj⟩
    have hside := other_side hjk
    subst j
    obtain ⟨t, ht, ht'⟩ := hA.proper (!k)
    have hs : Syll A (!k) t := ⟨ht, ht'⟩
    have hrev := hj.inv
    have hleft := Strand.single hs
    have hright := Strand.single hs.inv
    rw [Bool.not_not] at hrev hleft hright
    have htail := (hleft.mul hrev).mul hright
    refine ⟨_, N.mul_mem hx (hN.conj_mem _ (N.inv_mem hx) t), ?_, hj.mul htail⟩
    rcases hj.first with h | ⟨a, y, ha, hy, hxy⟩
    · exact (hx1 h.2).elim
    conv_lhs => lhs; rw [hxy]
    rw [mul_assoc]
    exact Strand.ne_one hA ha (hy.mul htail)
  obtain ⟨u, hu, hu1, hu'⟩ := hcy
  by_cases hki : i = k
  · subst i
    exact ⟨u, hu, hu1, hu'⟩
  rw [other_side hki]
  exact ⟨u⁻¹, N.inv_mem hu, inv_ne_one.mpr hu1, hu'.inv⟩

/-- The first two predicates allow an empty string and a prescribed first
syllable, respectively. In the latter, the syllable is checked separately. -/
def Front (A : Bool → Subgroup G) (i : Bool) (x : G) : Prop :=
  ∃ j, Strand A i j x

def Head (A : Bool → Subgroup G) (i : Bool) (a x : G) : Prop :=
  ∃ y, Front A (!i) y ∧ x = a * y

def Side (A : Bool → Subgroup G) (i : Bool) (x : G) : Prop :=
  ∃ a, Syll A i a ∧ Head A i a x

lemma Front.nil (A : Bool → Subgroup G) (i : Bool) : Front A i 1 :=
  ⟨i, Strand.nil i⟩

lemma Front.mul (hy : Front A j y) (hx : Strand A i j x) : Front A i (x * y) := by
  obtain ⟨k, hk⟩ := hy
  exact ⟨k, hx.mul hk⟩

lemma Front.cons (hy : Front A (!i) y) (hx : Syll A i x) : Front A i (x * y) := by
  obtain ⟨k, hk⟩ := hy
  exact ⟨k, .cons hx hk⟩

lemma Head.front (hx : Head A i a x) (ha : Syll A i a) : Front A i x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact hy.cons ha

lemma Head.ne_one (hx : Head A i a x) (hA : ProperAmalgam A) (ha : Syll A i a) :
    x ≠ 1 := by
  obtain ⟨y, ⟨j, hj⟩, rfl⟩ := hx
  exact Strand.ne_one hA ha hj

lemma Side.front (hx : Side A i x) : Front A i x := by
  obtain ⟨a, ha, h⟩ := hx
  exact h.front ha

lemma Side.ne_one (hx : Side A i x) (hA : ProperAmalgam A) : x ≠ 1 := by
  obtain ⟨a, ha, h⟩ := hx
  exact h.ne_one hA ha

lemma Head.merge (hx : Head A i c x) (ha : Syll A i a) (hc : Syll A i c)
    (hac : a⁻¹ * c ∉ A (!i)) : Front A i (a⁻¹ * x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← mul_assoc]
  exact hy.cons ⟨(A i).mul_mem ha.inv.1 hc.1, hac⟩

lemma Strand.lead (hx : Strand A (!i) i x) (hy : Front A i y) :
    Side A (!i) (x * y) := by
  rcases hx.first with h | ⟨a, z, ha, hz, rfl⟩
  · have he := h.1
    cases i <;> simp at he
  · exact ⟨a, ha, z * y, hy.mul hz, mul_assoc _ _ _⟩

def sign (e : Bool) (x : G) := cond e x x⁻¹

/-- The only rules on initial syllables needed for the substitutions. -/
structure Frame (u d : G) where
  P : Bool → G → Prop
  C : G → Prop
  ne : ∀ e z, P e z → z ≠ 1
  step : ∀ e z, z = 1 ∨ P e z ∨ C z → P e (sign e u * z)
  sep : ∀ e r z, P r z → C (sign e d * z)

/-- The string for the alternating generator is a y, where y starts and
ends on the other side. Both signs of the separator start in c and end in c⁻¹. -/
lemma make_frame (hA : ProperAmalgam A) (ha : Syll A i a)
    (hy : Strand A (!i) i y) (hc : Syll A i c) (hac : a⁻¹ * c ∉ A (!i))
    (hb : Syll A (!i) b) : Nonempty (Frame (a * y) (c * b * c⁻¹)) := by
  let P : Bool → G → Prop := fun e => cond e (Head A i a) (Side A (!i))
  refine ⟨⟨P, Head A i c, ?_, ?_, ?_⟩⟩
  · intro e z hz
    cases e
    · exact Side.ne_one hz hA
    · exact Head.ne_one hz hA ha
  · intro e z hz
    cases e
    · change Side A (!i) ((a * y)⁻¹ * z)
      rw [mul_inv_rev, mul_assoc]
      have hr := hy.inv
      rw [Bool.not_not] at hr
      apply hr.lead
      rcases hz with rfl | h | h
      · exact (Front.nil A (!i)).cons ha.inv
      · exact (Side.front h).cons ha.inv
      · exact h.merge ha hc hac
    · change Head A i a (a * y * z)
      refine ⟨y * z, Front.mul ?_ hy, mul_assoc _ _ _⟩
      rcases hz with rfl | h | h
      · exact Front.nil _ _
      · exact Head.front h ha
      · exact h.front hc
  · intro e r z hz
    have hca : c⁻¹ * a ∉ A (!i) := by
      intro h
      exact hac (by simpa only [mul_inv_rev, inv_inv] using (A (!i)).inv_mem h)
    have hfront : Front A i (c⁻¹ * z) := by
      cases r
      · exact (Side.front hz).cons hc.inv
      · exact Head.merge hz hc ha hca
    have hs : Syll A (!i) (sign e b) := by
      cases e
      · exact hb.inv
      · exact hb
    have he : sign e (c * b * c⁻¹) = c * sign e b * c⁻¹ := by
      cases e
      · exact conj_inv
      · rfl
    rw [he, mul_assoc, mul_assoc]
    refine ⟨_, ?_, rfl⟩
    exact Front.cons (by rw [Bool.not_not]; exact hfront) hs

lemma find_frame (hA : ProperAmalgam A)
    (big : ∃ i, ∃ a ∈ A i, a ∉ A (!i) ∧ ∃ c ∈ A i, c ∉ A (!i) ∧ a⁻¹ * c ∉ A (!i))
    (N : Subgroup G) [N.Normal] (hn : ¬ N ≤ edge A) :
    ∃ u ∈ N, ∃ d, Nonempty (Frame u d) := by
  obtain ⟨i, p, hp, hp', q, hq, hq', hpq⟩ := big
  obtain ⟨u, hu, hu1, hw⟩ := even_word hA N hn i
  rcases hw.first with he | ⟨a, y, ha, hy, rfl⟩
  · exact (hu1 he.2).elim
  obtain ⟨b, hb, hb'⟩ := hA.proper (!i)
  have hsep : ∃ c, Syll A i c ∧ a⁻¹ * c ∉ A (!i) := by
    by_cases h : a⁻¹ * p ∈ A (!i)
    · refine ⟨q, ⟨hq, hq'⟩, fun h' => hpq ?_⟩
      simpa [mul_assoc] using (A (!i)).mul_mem ((A (!i)).inv_mem h) h'
    · exact ⟨p, ⟨hp, hp'⟩, h⟩
  obtain ⟨c, hc, hac⟩ := hsep
  exact ⟨_, hu, _, make_frame hA ha hy hc hac (b := b) ⟨hb, hb'⟩⟩

variable {u d : G}

lemma Frame.powers (F : Frame u d) (e : Bool) {n : ℕ} (hn : 0 < n) {z : G}
    (hz : z = 1 ∨ F.P e z ∨ F.C z) : F.P e (sign e (u ^ n) * z) := by
  have he : sign e (u ^ n) = sign e u ^ n := by
    cases e
    · exact (inv_pow _ _).symm
    · rfl
  rw [he]
  clear he
  induction n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    apply F.step
    cases n with
    | zero => simpa only [pow_zero, one_mul] using hz
    | succ n => exact Or.inr (Or.inl (ih (Nat.succ_pos _)))

def turn (u d : G) (i : ℕ) := u ^ (i + 1) * d

def substitute (u d : G) (m : ℕ → ℕ) (i : ℕ) :=
  turn u d i * u ^ m i * (turn u d i)⁻¹

def eval (f : ℕ → G) (w : List (ℕ × Bool)) := FreeGroup.lift f (FreeGroup.mk w)

lemma eval_nil (f : ℕ → G) : eval f [] = 1 := rfl

lemma eval_cons (f : ℕ → G) (i : ℕ) (e : Bool) (w : List (ℕ × Bool)) :
    eval f ((i,e) :: w) = sign e (f i) * eval f w := by
  simp only [eval, FreeGroup.lift_mk, List.map_cons, List.prod_cons, sign]

lemma strip (u d : G) (m : ℕ → ℕ) (i : ℕ) (e : Bool) (w : List (ℕ × Bool)) :
    (turn u d i)⁻¹ * eval (substitute u d m) ((i,e) :: w) =
      sign e (u ^ m i) * ((turn u d i)⁻¹ * eval (substitute u d m) w) := by
  have h : sign e (substitute u d m i) =
      turn u d i * sign e (u ^ m i) * (turn u d i)⁻¹ := by
    cases e
    · exact conj_inv
    · rfl
  rw [eval_cons, h]
  simp only [mul_assoc, inv_mul_cancel_left]

lemma cancel_pow (u : G) {m n : ℕ} (h : m ≤ n) : (u ^ m)⁻¹ * u ^ n = u ^ (n-m) := by
  calc
    _ = (u ^ m)⁻¹ * (u ^ m * u ^ (n-m)) := by rw [pow_mul_pow_sub u h]
    _ = _ := inv_mul_cancel_left _ _

/-- Passing between distinct conjugators leaves a nonzero power of u. -/
lemma Frame.cross (F : Frame u d) {i j : ℕ} (hij : i ≠ j) {r : Bool} {z : G}
    (hz : F.P r z) : F.C ((turn u d i)⁻¹ * (turn u d j * z)) := by
  have hc : F.C (d * z) := F.sep true r z hz
  unfold turn
  rw [mul_inv_rev, mul_assoc, mul_assoc (u ^ (j+1)), ← mul_assoc (u ^ (i+1))⁻¹]
  rcases lt_or_gt_of_ne hij with hij | hji
  · have h := Nat.succ_lt_succ hij
    rw [cancel_pow u h.le]
    exact F.sep false true _ (F.powers true (Nat.sub_pos_of_lt h) (Or.inr (Or.inr hc)))
  · have h := Nat.succ_lt_succ hji
    rw [← inv_pow_sub u h.le, inv_pow]
    exact F.sep false false _ (F.powers false (Nat.sub_pos_of_lt h) (Or.inr (Or.inr hc)))

/-- Removing the first conjugator exposes the sign of the first letter. -/
lemma Frame.leading (F : Frame u d) (m : ℕ → ℕ) (hm : ∀ i, 0 < m i)
    (w : List (ℕ × Bool)) (i : ℕ) (e : Bool)
    (hr : FreeGroup.IsReduced ((i,e) :: w)) :
    F.P e ((turn u d i)⁻¹ * eval (substitute u d m) ((i,e) :: w)) := by
  induction w generalizing i e with
  | nil =>
    rw [strip, eval_nil, mul_one]
    apply F.powers e (hm i)
    right; right
    unfold turn
    rw [mul_inv_rev]
    have hp := F.powers false (Nat.succ_pos i) (z := 1) (Or.inl rfl)
    rw [mul_one] at hp
    exact F.sep false false _ hp
  | cons p w ih =>
    obtain ⟨j, r⟩ := p
    obtain ⟨he, ht⟩ := FreeGroup.isReduced_cons_cons.mp hr
    have hp := ih j r ht
    rw [strip]
    apply F.powers e (hm i)
    right
    by_cases hij : i = j
    · have her : e = r := he hij
      subst j; subst r
      exact Or.inl hp
    · have hc := F.cross hij hp
      rw [mul_inv_cancel_left] at hc
      exact Or.inr hc

lemma Frame.free_eval (F : Frame u d) (m : ℕ → ℕ) (hm : ∀ i, 0 < m i)
    (w : FreeGroup ℕ) (hw : w ≠ 1) : FreeGroup.lift (substitute u d m) w ≠ 1 := by
  have hr := FreeGroup.isReduced_toWord (x := w)
  have hn : w.toWord ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
  rw [← FreeGroup.mk_toWord (x := w)]
  change eval (substitute u d m) w.toWord ≠ 1
  generalize w.toWord = l at hr hn ⊢
  cases l with
  | nil => contradiction
  | cons p l =>
    obtain ⟨i, e⟩ := p
    have hp := F.leading m hm l i e hr
    have hc := F.sep true e _ hp
    have hf := F.powers true (Nat.succ_pos i) (Or.inr (Or.inr hc))
    change F.P true (u ^ (i + 1) * (d * ((turn u d i)⁻¹ *
      eval (substitute u d m) ((i,e) :: l)))) at hf
    rw [← mul_assoc] at hf
    change F.P true (turn u d i * ((turn u d i)⁻¹ *
      eval (substitute u d m) ((i,e) :: l))) at hf
    rw [mul_inv_cancel_left] at hf
    exact F.ne true _ hf

end FreePair

open FreePair

theorem free_contra {G : Type*} [Group G] {A : Bool → Subgroup G}
    (hA : ProperAmalgam A)
    (big : ∃ i, ∃ a ∈ A i, a ∉ A (!i) ∧ ∃ c ∈ A i, c ∉ A (!i) ∧ a⁻¹ * c ∉ A (!i))
    (N : Subgroup G) [hN : N.Normal] (hn : ¬ N ≤ edge A)
    (D : Subgroup G) (law : HasLaw D)
    (hp : ∀ x ∈ N, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ D) : False := by
  obtain ⟨u, hu, d, ⟨F⟩⟩ := find_frame hA big N hn
  have hs (i : ℕ) := hp _ (hN.conj_mem _ hu (turn u d i))
  let m (i : ℕ) := Classical.choose (hs i)
  have hm (i : ℕ) : 0 < m i := (Classical.choose_spec (hs i)).1
  have hD (i : ℕ) : substitute u d m i ∈ D := by
    have h : (turn u d i * u * (turn u d i)⁻¹) ^ m i ∈ D :=
      (Classical.choose_spec (hs i)).2
    rw [conj_pow] at h
    exact h
  obtain ⟨w, hw, hwD⟩ := law
  exact F.free_eval m hm w hw (hwD _ hD)

end K196
