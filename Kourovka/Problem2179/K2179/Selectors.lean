import K2179.Recurrence

/-!
# Oriented finite window selectors

Sites use the doubled grid of K2179.Recurrence. A shift by one physical unit
therefore moves by two sites. At a negative occurrence read towards the left
and complement signs. The finite synthesis below uses exactly the three
adjacent intersection operations and disjoint unions inside one basic atom.
The derivations are uniform in the labelling.
-/

namespace K2179.Selectors

open K2179.Recurrence

/-- The physical coordinate of the centre is site/2. -/
structure Occ where
  site : ℤ
  pos : Bool
  deriving DecidableEq

def Occ.atOffset (p : Occ) (i : ℤ) : ℤ :=
  if p.pos then p.site + i else p.site - i

def Occ.move (p : Occ) (k : ℤ) : Occ :=
  ⟨p.atOffset (2 * k), p.pos⟩

def sign (ρ : Labels) (p : Occ) (i : ℤ) : Bool :=
  if p.pos then ρ (p.site + i) else !(ρ (p.site - i))

/-- The alphabet includes parity and the signs of *all* intervening sites. -/
def word (ρ : Labels) (r : ℕ) (p : Occ) : Window r :=
  (⟨(p.site % 2).toNat, by omega⟩, fun i => sign ρ p i.val)

variable {ρ σ : Labels} {p q : Occ} {r s n : ℕ} {i k : ℤ}

@[simp] theorem Occ.move_zero (p : Occ) : p.move 0 = p := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [move, atOffset]

theorem Occ.move_add (p : Occ) (i j : ℤ) :
    (p.move i).move j = p.move (i + j) := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [move, atOffset] <;> omega

theorem Occ.move_parity (p : Occ) (k : ℤ) : (p.move k).site % 2 = p.site % 2 := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [move, atOffset]

theorem sign_move (ρ : Labels) (p : Occ) (k i : ℤ) :
    sign ρ (p.move k) i = sign ρ p (2 * k + i) := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [sign, Occ.move, Occ.atOffset, add_assoc, sub_sub]

private theorem offset_bound (i : Offset r) : i.val.natAbs ≤ r := by
  have h := Finset.mem_Icc.mp i.property
  omega

theorem word_eq :
    word ρ r p = word σ r q ↔
      p.site % 2 = q.site % 2 ∧
      ∀ i : ℤ, i.natAbs ≤ r → sign ρ p i = sign σ q i := by
  constructor
  · intro h
    have hp : (p.site % 2).toNat = (q.site % 2).toNat :=
      congrArg (fun w : Window r => w.1.val) h
    refine ⟨by omega, ?_⟩
    intro i hi
    let t : Offset r := ⟨i, Finset.mem_Icc.mpr (by omega)⟩
    exact congrArg (fun w : Window r => w.2 t) h
  · rintro ⟨hp, hs⟩
    refine Prod.ext (Fin.ext (congrArg Int.toNat hp)) ?_
    funext i
    exact hs i.val (offset_bound i)

theorem word_shrink (h : word ρ r p = word σ r q) (hs : s ≤ r) :
    word ρ s p = word σ s q := by
  obtain ⟨hp, hh⟩ := word_eq.mp h
  exact word_eq.mpr ⟨hp, fun i hi => hh i (hi.trans hs)⟩

theorem word_move (h : word ρ r p = word σ r q) (hk : 2 * k.natAbs + s ≤ r) :
    word ρ s (p.move k) = word σ s (q.move k) := by
  obtain ⟨hp, hh⟩ := word_eq.mp h
  refine word_eq.mpr ⟨by rw [Occ.move_parity, Occ.move_parity, hp], ?_⟩
  intro i hi
  rw [sign_move, sign_move]
  exact hh _ (by omega)

theorem word_same (h : word ρ r p = word ρ r q) : Same ρ r p.site q.site := by
  rcases p with ⟨x, b⟩
  rcases q with ⟨y, c⟩
  cases b <;> cases c
  · obtain ⟨hp, hw⟩ := word_eq.mp h
    refine Or.inl ⟨hp, ?_⟩
    intro i hi
    simpa [sign, sub_neg_eq_add] using hw (-i) (by omega)
  · exact Same.symm (Or.inr (reversed_iff_backWord.mpr h.symm))
  · exact Or.inr (reversed_iff_backWord.mpr h)
  · exact Or.inl (straight_iff_frontWord.mpr h)

theorem word_unique_at_site (h : word ρ r p = word ρ r q) (hs : p.site = q.site) :
    p = q := by
  rcases p with ⟨x, b⟩
  rcases q with ⟨y, c⟩
  change x = y at hs
  subst y
  have h0 := (word_eq.mp h).2 0 (by simp)
  cases b <;> cases c <;> cases hv : ρ x <;> simp [sign, hv] at h0 ⊢

/-- No basic class uses both directions at one site or comes too close to itself. -/
def Spaced (ρ : Labels) (r L : ℕ) : Prop :=
  ∀ p q, word ρ r p = word ρ r q → (p.site - q.site).natAbs ≤ L → p = q

theorem basic_partition (hρ : QuasiPeriodic ρ) (L : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ Finite (Window r) ∧ Spaced ρ r L := by
  obtain ⟨r, hr, hs⟩ := hρ.uniform_separation (L + 1)
  refine ⟨r, by omega, by classical exact inferInstance, ?_⟩
  intro p q h hd
  have hw := word_same h
  apply word_unique_at_site h
  rcases lt_trichotomy p.site q.site with hlt | he | hgt
  · exact (hs _ _ hlt (by omega) hw).elim
  · exact he
  · exact (hs _ _ hgt (by omega) hw.symm).elim

section Symmetry

/-- Physical translation by a and reflection about a/2. Both preserve site parity. -/
def translate (a : ℤ) (ρ : Labels) : Labels := fun t => ρ (t - 2 * a)
def reflect (a : ℤ) (ρ : Labels) : Labels := fun t => !(ρ (2 * a - t))
def Occ.translated (p : Occ) (a : ℤ) : Occ := ⟨p.site + 2 * a, p.pos⟩
def Occ.reflected (p : Occ) (a : ℤ) : Occ := ⟨2 * a - p.site, !p.pos⟩

theorem move_translate (p : Occ) (a k : ℤ) :
    (p.translated a).move k = (p.move k).translated a := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [Occ.translated, Occ.move, Occ.atOffset] <;> omega

theorem move_reflect (p : Occ) (a k : ℤ) :
    (p.reflected a).move k = (p.move k).reflected a := by
  rcases p with ⟨x, b⟩
  cases b <;> simp [Occ.reflected, Occ.move, Occ.atOffset] <;> omega

theorem word_translate (ρ : Labels) (p : Occ) (a : ℤ) (r : ℕ) :
    word (translate a ρ) r (p.translated a) = word ρ r p := by
  refine word_eq.mpr ⟨by simp [Occ.translated], ?_⟩
  intro i _
  rcases p with ⟨x, b⟩
  cases b <;> simp only [sign, Occ.translated, translate, Bool.false_eq_true,
    ↓reduceIte] <;> congr 2 <;> omega

theorem word_reflect (ρ : Labels) (p : Occ) (a : ℤ) (r : ℕ) :
    word (reflect a ρ) r (p.reflected a) = word ρ r p := by
  refine word_eq.mpr ⟨?_, ?_⟩
  · change (2 * a - p.site) % 2 = p.site % 2
    omega
  intro i _
  rcases p with ⟨x, b⟩
  cases b <;> simp [sign, Occ.reflected, reflect] <;> congr 1 <;> omega

end Symmetry

/-- One rule on all labellings. Only the spacing conclusion needs recurrence. -/
abbrev Rule := Labels → Occ → Prop

def Depends (s : ℕ) (P : Rule) : Prop :=
  ∀ ρ σ p q, word ρ s p = word σ s q → (P ρ p ↔ P σ q)

/-- Derivations only use pieces of one specified atom. The right argument of
a shifted intersection may belong to a different atom. -/
inductive Derivable (r : ℕ) : Window r → Rule → Prop
  | atom (a : Window r) : Derivable r a (fun ρ p => word ρ r p = a)
  | empty (a : Window r) : Derivable r a (fun _ _ => False)
  | meet {a b : Window r} {P Q : Rule} (k : ℤ) (hk : k.natAbs ≤ 1)
      (hP : Derivable r a P) (hQ : Derivable r b Q) :
      Derivable r a (fun ρ p => P ρ p ∧ Q ρ (p.move k))
  | unite {a : Window r} {P Q : Rule} (hP : Derivable r a P) (hQ : Derivable r a Q)
      (hd : ∀ ρ p, P ρ p → Q ρ p → False) :
      Derivable r a (fun ρ p => P ρ p ∨ Q ρ p)

variable {a b : Window r} {P Q : Rule}

theorem Derivable.congr (hP : Derivable r a P) (he : ∀ ρ p, P ρ p ↔ Q ρ p) :
    Derivable r a Q := by
  have e : P = Q := funext fun ρ => funext fun p => propext (he ρ p)
  rw [← e]
  exact hP

theorem Derivable.subset (h : Derivable r a P) : ∀ ρ p, P ρ p → word ρ r p = a := by
  induction h with
  | atom => exact fun _ _ h => h
  | empty => exact fun _ _ h => h.elim
  | meet _ _ _ _ ih _ => exact fun ρ p h => ih ρ p h.1
  | unite _ _ _ ih ik => exact fun ρ p h => Or.elim h (ih ρ p) (ik ρ p)

theorem Derivable.depends (h : Derivable r a P) : ∃ s, Depends s P := by
  induction h with
  | atom a =>
    refine ⟨r, ?_⟩
    intro ρ σ p q hw
    exact ⟨fun he => hw.symm.trans he, fun he => hw.trans he⟩
  | empty => exact ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | meet k hk _ _ ih ik =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := ik
    refine ⟨u + v + 2, ?_⟩
    intro ρ σ p q hw
    exact and_congr (hu _ _ _ _ (word_shrink hw (by omega)))
      (hv _ _ _ _ (word_move (k := k) hw (by omega)))
  | unite _ _ _ ih ik =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := ik
    refine ⟨u + v, ?_⟩
    intro ρ σ p q hw
    exact or_congr (hu _ _ _ _ (word_shrink hw (by omega)))
      (hv _ _ _ _ (word_shrink hw (by omega)))

theorem Derivable.equivariant (h : Derivable r a P) (ρ : Labels) (p : Occ) (c : ℤ) :
    (P (translate c ρ) (p.translated c) ↔ P ρ p) ∧
    (P (reflect c ρ) (p.reflected c) ↔ P ρ p) := by
  obtain ⟨s, hs⟩ := h.depends
  exact ⟨hs _ _ _ _ (word_translate ρ p c s), hs _ _ _ _ (word_reflect ρ p c s)⟩

theorem Derivable.finite_union {ι : Type} [Fintype ι]
    (F : ι → Rule) (hf : ∀ i, Derivable r a (F i))
    (hd : ∀ i j ρ p, F i ρ p → F j ρ p → i = j) :
    Derivable r a (fun ρ p => ∃ i, F i ρ p) := by
  classical
  suffices hs : ∀ s : Finset ι, Derivable r a (fun ρ p => ∃ i ∈ s, F i ρ p) by
    exact (hs Finset.univ).congr (by intros; simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (Derivable.empty a).congr (by intros; simp)
  | @insert i s hi ih =>
    have hjoin := Derivable.unite (hf i) ih (by
      intro ρ p hp
      rintro ⟨j, hj, hq⟩
      exact hi ((hd j i ρ p hq hp) ▸ hj))
    exact hjoin.congr (fun ρ p => (Finset.exists_mem_insert i s (fun j => F j ρ p)).symm)

/-- Every atom has the indicated subselector. -/
def Available (r : ℕ) (P : Rule) : Prop :=
  ∀ a : Window r, Derivable r a (fun ρ p => word ρ r p = a ∧ P ρ p)

theorem Available.congr (hP : Available r P) (he : ∀ ρ p, P ρ p ↔ Q ρ p) :
    Available r Q :=
  fun a => (hP a).congr (fun ρ p => and_congr Iff.rfl (he ρ p))

theorem available_atom (r : ℕ) (A : Window r → Prop) :
    Available r (fun ρ p => A (word ρ r p)) := by
  intro a
  by_cases h : A a
  · apply (Derivable.atom a).congr
    intro ρ p
    exact ⟨fun he => ⟨he, Eq.mp (congrArg A he.symm) h⟩, And.left⟩
  · apply (Derivable.empty a).congr
    intro ρ p
    exact ⟨False.elim, fun ⟨he, hp⟩ => h (he ▸ hp)⟩

theorem Available.and (hP : Available r P) (hQ : Available r Q) :
    Available r (fun ρ p => P ρ p ∧ Q ρ p) := by
  intro a
  apply (Derivable.meet 0 (by simp) (hP a) (hQ a)).congr
  intro ρ p
  rw [Occ.move_zero]
  exact ⟨fun ⟨⟨he, hp⟩, _, hq⟩ => ⟨he, hp, hq⟩,
    fun ⟨he, hp, hq⟩ => ⟨⟨he, hp⟩, he, hq⟩⟩

/-- To test the adjacent occurrence, split into disjoint cases for its atom.
Each case uses one shifted intersection with the current atom. -/
theorem Available.adjacent (hP : Available r P) (k : ℤ) (hk : k.natAbs ≤ 1) :
    Available r (fun ρ p => P ρ (p.move k)) := by
  classical
  intro a
  let F : Window r → Rule := fun b ρ p =>
    word ρ r p = a ∧ word ρ r (p.move k) = b ∧ P ρ (p.move k)
  have hf : ∀ b, Derivable r a (F b) :=
    fun b => Derivable.meet k hk (Derivable.atom a) (hP b)
  have hd : ∀ b c ρ p, F b ρ p → F c ρ p → b = c :=
    fun _ _ _ _ h₁ h₂ => h₁.2.1.symm.trans h₂.2.1
  apply (Derivable.finite_union F hf hd).congr
  intro ρ p
  constructor
  · rintro ⟨_, he, _, hp⟩
    exact ⟨he, hp⟩
  · rintro ⟨he, hp⟩
    exact ⟨_, he, rfl, hp⟩

theorem Available.shift (hP : Available r P) (k : ℤ) :
    Available r (fun ρ p => P ρ (p.move k)) := by
  induction k using Int.induction_on with
  | zero => simpa only [Occ.move_zero] using hP
  | succ i ih =>
    apply (ih.adjacent 1 (by simp)).congr
    intro ρ p
    rw [Occ.move_add, add_comm (1 : ℤ)]
  | pred i ih =>
    apply (ih.adjacent (-1) (by simp)).congr
    intro ρ p
    rw [Occ.move_add, show (-1 : ℤ) + -(i : ℤ) = -(i : ℤ) - 1 by omega]

theorem Available.forall_finite {ι : Type} [Fintype ι]
    (F : ι → Rule) (hf : ∀ i, Available r (F i)) :
    Available r (fun ρ p => ∀ i, F i ρ p) := by
  classical
  suffices hs : ∀ s : Finset ι, Available r (fun ρ p => ∀ i ∈ s, F i ρ p) by
    exact (hs Finset.univ).congr (by intros; simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact (available_atom r (fun _ => True)).congr (by intros; simp)
  | @insert i s _ ih =>
    exact ((hf i).and ih).congr (fun ρ p => (Finset.forall_mem_insert i s (fun j => F j ρ p)).symm)

/-- A radius-one atom already sees the sign at the centre and the next
half-integer site. Moving by integral units recovers every signed offset. -/
theorem available_sign (hr : 1 ≤ r) (i : ℤ) (b : Bool) :
    Available r (fun ρ p => sign ρ p i = b) := by
  let j : Offset r := ⟨i % 2, Finset.mem_Icc.mpr (by omega)⟩
  apply ((available_atom r (fun w => w.2 j = b)).shift (i / 2)).congr
  intro ρ p
  change (sign ρ (p.move (i / 2)) (i % 2) = b ↔ sign ρ p i = b)
  rw [sign_move, show 2 * (i / 2) + i % 2 = i by omega]

theorem available_word (hr : 1 ≤ r) (w : Window n) :
    Available r (fun ρ p => word ρ n p = w) := by
  classical
  have hpar := available_atom r (fun v => v.1 = w.1)
  have hb := Available.forall_finite
    (fun (i : Offset n) ρ p => sign ρ p i.val = w.2 i)
    (fun i => available_sign hr i.val (w.2 i))
  apply (hpar.and hb).congr
  intro ρ p
  constructor
  · rintro ⟨hp, he⟩
    exact Prod.ext hp (funext he)
  · intro he
    exact ⟨congrArg Prod.fst he, fun i => congrArg (fun v : Window n => v.2 i) he⟩

theorem available_window (hr : 1 ≤ r) (A : Window n → Prop) :
    Available r (fun ρ p => A (word ρ n p)) := by
  classical
  intro a
  let F : Window n → Rule := fun w ρ p =>
    word ρ r p = a ∧ word ρ n p = w ∧ A w
  have hf : ∀ w, Derivable r a (F w) := by
    intro w
    by_cases hw : A w
    · exact ((available_word hr w) a).congr (by intro ρ p; simp [F, hw])
    · exact (Derivable.empty a).congr (by intro ρ p; simp [F, hw])
  have hd : ∀ b c ρ p, F b ρ p → F c ρ p → b = c :=
    fun _ _ _ _ h₁ h₂ => h₁.2.1.symm.trans h₂.2.1
  apply (Derivable.finite_union F hf hd).congr
  intro ρ p
  constructor
  · rintro ⟨w, he, hw, hh⟩
    exact ⟨he, Eq.mp (congrArg A hw.symm) hh⟩
  · rintro ⟨he, hp⟩
    exact ⟨_, he, rfl, hp⟩

theorem Depends.available (h : Depends n P) (hr : 1 ≤ r) : Available r P := by
  let A : Window n → Prop := fun w => ∃ ρ p, word ρ n p = w ∧ P ρ p
  apply (available_window hr A).congr
  intro ρ p
  constructor
  · rintro ⟨σ, q, he, hq⟩
    exact (h σ ρ q p he).mp hq
  · exact fun hp => ⟨ρ, p, rfl, hp⟩

/-- Exact characterization of the rules generated in an individual atom. -/
theorem derivable_iff (hr : 1 ≤ r) :
    Derivable r a P ↔ (∃ s, Depends s P) ∧ (∀ ρ p, P ρ p → word ρ r p = a) := by
  refine ⟨fun h => ⟨h.depends, h.subset⟩, ?_⟩
  rintro ⟨⟨s, hs⟩, sub⟩
  apply (hs.available hr a).congr
  exact fun ρ p => ⟨And.right, fun hp => ⟨sub _ _ hp, hp⟩⟩

/-- A selector specified only on the chosen labelled line is the restriction of
one derivation valid simultaneously on all labellings. -/
theorem synthesize_on (hr : 1 ≤ r) (C : Occ → Prop)
    (hl : ∀ p q, word ρ n p = word ρ n q → (C p ↔ C q))
    (hc : ∀ p, C p → word ρ r p = a) :
    ∃ P : Rule, Derivable r a P ∧ ∀ p, P ρ p ↔ C p := by
  let A : Window n → Prop := fun w => ∃ p, word ρ n p = w ∧ C p
  refine ⟨_, available_window hr A a, ?_⟩
  intro p
  constructor
  · rintro ⟨_, q, he, hq⟩
    exact (hl q p he).mp hq
  · exact fun hp => ⟨hc p hp, p, rfl, hp⟩

#print axioms basic_partition
#print axioms Derivable.equivariant
#print axioms Available.shift
#print axioms available_window
#print axioms derivable_iff
#print axioms synthesize_on

end K2179.Selectors
