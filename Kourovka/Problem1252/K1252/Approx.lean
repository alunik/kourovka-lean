import K1252.ApproxLimit
import K1252.PeriodicTower

/-! Realizing a finite ordered edge diagram by triangular integer shifts.
The prefix p records the old blocks. At each refinement, split the labels
according to the new source coordinate. -/
set_option autoImplicit false
noncomputable section
namespace K1252.Approx
open Filter Topology Periodic
variable {V B ι : Type} [Finite V] [LinearOrder V]

/-- A separate shift is allowed for each label. In recursive calls a label
includes the coordinates already assigned to its source. -/
def SingleBlock (p : V → B) (E : ι → V → V → Prop) : Prop :=
  ∀ i v w v' w', E i v w → E i v' w' → p v = p v' ∧ p w = p w'

def Functional (E : ι → V → V → Prop) : Prop :=
  ∀ i v w w', E i v w → E i v w' → w = w'

def Ratios (x : ℕ → V → ℝ) (E : ι → V → V → Prop) : Prop :=
  ∀ i v w v' w', E i v w → E i v' w' → v ≠ v' →
    Tendsto (fun k => (x k w - x k w') / (x k v - x k v')) atTop (𝓝 1)

/-- Split at least one current block without reversing any strict comparisons. -/
theorem refine_blocks (x : ℕ → V → ℝ) (hx : ∀ k, StrictMono (x k))
    (p : V → B) (E : ι → V → V → Prop) (hf : Functional E)
    (hr : Ratios x E) (hb : SingleBlock p E) (hp : ∃ a b, p a = p b ∧ a ≠ b) :
    ∃ (z : V → ℤ) (s : ι → ℤ),
      (∀ a b, p a = p b → a < b → z a ≤ z b) ∧
      (∃ a b, p a = p b ∧ z a ≠ z b) ∧
      ∀ i v w, E i v w → z w = z v + s i := by
  obtain ⟨y, hym, hys, hyd⟩ := scale_limit x hx p hp
  obtain ⟨z, hlt, heq, hdiff⟩ := integerize y
  have hz (i : ι) (v w v' w' : V) (h : E i v w) (h' : E i v' w') :
      z w - z w' = z v - z v' := by
    by_cases e : v = v'
    · subst v'
      rw [hf _ _ _ _ h h', sub_self, sub_self]
    obtain ⟨hpv, hpw⟩ := hb _ _ _ _ _ h h'
    exact hdiff _ _ _ _ (hyd v v' w w' hpv hpw e (hr _ _ _ _ _ h h' e))
  have shift (i : ι) : ∃ s : ℤ, ∀ v w, E i v w → z w = z v + s := by
    by_cases h : ∃ v w, E i v w
    · obtain ⟨v',w',h'⟩ := h
      refine ⟨z w' - z v', ?_⟩
      intro v w hw
      have := hz i v w v' w' hw h'
      omega
    exact ⟨0, fun v w hw => (h ⟨v,w,hw⟩).elim⟩
  choose s hs using shift
  refine ⟨z, s, ?_, ?_, hs⟩
  · intro a b ep hab
    rcases (hym a b ep hab).eq_or_lt with e|e
    · exact (heq a b e).le
    exact (hlt a b e).le
  · obtain ⟨a,b,ep,hne⟩ := hys
    refine ⟨a,b,ep,?_⟩
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact (hlt _ _ lt).ne
    exact (hlt _ _ gt).ne'

def ties (p : V → B) : Finset (V × V) := by
  classical
  let _ := Fintype.ofFinite V
  exact Finset.univ.filter fun e => p e.1 = p e.2

omit [LinearOrder V] in
theorem mem_ties (p : V → B) (e : V × V) : e ∈ ties p ↔ p e.1 = p e.2 := by
  classical
  simp [ties]

omit [LinearOrder V] in
theorem fewer_ties (p : V → B) (z : V → ℤ) (hp : ∃ a b, p a = p b ∧ z a ≠ z b) :
    (ties (fun v => (p v, z v))).card < (ties p).card := by
  apply Finset.card_lt_card
  constructor
  · intro e he
    exact (mem_ties p e).mpr (congrArg Prod.fst ((mem_ties _ e).mp he))
  · obtain ⟨a,b,he,hn⟩ := hp
    intro h
    have hh := h ((mem_ties p (a,b)).mpr he)
    exact hn (congrArg Prod.snd ((mem_ties _ (a,b)).mp hh))

def RealizedWithin (p : V → B) (E : ι → V → V → Prop) : Prop :=
  ∃ (d : ℕ) (f : V → C d) (Y : ι → Perm (C d)),
    (∀ a b, p a = p b → a < b → f a < f b) ∧ (∀ i, W d (Y i)) ∧
    ∀ i v w, E i v w → act (f v) (Y i) = f w


/-- The induction only compares vertices within an old block, as earlier
coordinates have already ordered every pair in different blocks. -/
theorem realize_aux (x : ℕ → V → ℝ) (hx : ∀ k, StrictMono (x k)) (n : ℕ) :
    ∀ {B ι : Type} (p : V → B) (E : ι → V → V → Prop), (ties p).card < n →
      Functional E → Ratios x E → SingleBlock p E → RealizedWithin p E := by
  induction n with
  | zero =>
    intro B ι p E hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro B ι p E hn hf hr hb
    by_cases hp : ∃ a b, p a = p b ∧ a ≠ b
    · obtain ⟨z, s, hm, ht, hs⟩ := refine_blocks x hx p E hf hr hb hp
      let p' := fun v => (p v, z v)
      let E' := fun (j : ι × ℤ) v w => E j.1 v w ∧ z v = j.2
      have hn' : (ties p').card < n :=
        lt_of_lt_of_le (fewer_ties p z ht) (Nat.le_of_lt_succ hn)
      have hf' : Functional E' := fun i v w w' h h' => hf i.1 v w w' h.1 h'.1
      have hr' : Ratios x E' :=
        fun i v w v' w' h h' e => hr i.1 v w v' w' h.1 h'.1 e
      have hb' : SingleBlock p' E' := by
        intro i v w v' w' h h'
        obtain ⟨ev,ew⟩ := hb _ _ _ _ _ h.1 h'.1
        have hv : z v = z v' := h.2.trans h'.2.symm
        exact ⟨Prod.ext ev hv, Prod.ext ew (by
          change z w = z w'
          rw [hs i.1 v w h.1, hs i.1 v' w' h'.1, hv])⟩
      obtain ⟨d, f, Y, hmono, hW, hact⟩ := ih p' E' hn' hf' hr' hb'
      refine ⟨d+1, fun v => toLex (z v, f v),
        fun i => step d (s i) (fun k => Y (i,k)), ?_, ?_, ?_⟩
      · intro a b e lt
        change toLex (z a, f a) < toLex (z b, f b)
        apply Prod.Lex.toLex_lt_toLex.mpr
        rcases (hm a b e lt).eq_or_lt with eq|le
        · exact Or.inr ⟨eq, hmono _ _ (Prod.ext e eq) lt⟩
        exact Or.inl le
      · exact fun i => W_step _ fun k => hW (i,k)
      · intro i v w h
        have hh := hact (i, z v) v w ⟨h,rfl⟩
        change toLex (z v + s i, act (f v) (Y (i,z v))) = toLex (z w, f w)
        rw [hh, hs i v w h]
    refine ⟨0, fun _ => origin 0, fun _ => 1, ?_, fun _ => trivial, ?_⟩
    · intro a b e lt
      exact (hp ⟨a,b,e,lt.ne⟩).elim
    · intro i v w _
      rfl

/-- Finite nearly translational diagrams have an exact triangular integer model. -/
theorem realize (E : ι → V → V → Prop) (x : ℕ → V → ℝ)
    (hx : ∀ k, StrictMono (x k))
    (hf : ∀ i v w w', E i v w → E i v w' → w = w')
    (hr : ∀ i v w v' w', E i v w → E i v' w' → v ≠ v' →
      Tendsto (fun k => (x k w - x k w') / (x k v - x k v')) atTop (𝓝 1)) :
    ∃ (d : ℕ) (f : V → Periodic.C d) (Y : ι → Perm (Periodic.C d)),
      StrictMono f ∧ (∀ i, Periodic.W d (Y i)) ∧
      ∀ i v w, E i v w → act (f v) (Y i) = f w := by
  let p : V → Unit := fun _ => ()
  obtain ⟨d, f, Y, hm, hW, he⟩ := realize_aux x hx ((ties p).card+1)
    p E (Nat.lt_succ_self _) hf hr (fun _ _ _ _ _ _ _ => ⟨rfl,rfl⟩)
  exact ⟨d, f, Y, fun {a b} => hm a b rfl, hW, he⟩

#print axioms realize
end K1252.Approx

