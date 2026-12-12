import K2180.Inflation

/-! Finite digit streams, with an invariant default digit. The crucial
separation condition is stated in terms of all integer powers, without
using a quotient order on the orbitals. -/
noncomputable section
namespace K2180.Inflation

open Set

variable {X : Type} [LinearOrder X]

/-- All three comparison signs occur between two distinct orbitals. -/
def Rich (f : X ≃o X) : Prop :=
  ∀ x y : X, (∀ n : ℤ, (f ^ n) x < y) → ∀ c : Ordering,
    ∃ z : X, x < z ∧ z < y ∧ cmp (f z) z = c

def Flanked (f : X ≃o X) : Prop :=
  ∀ x : X, (∃ a, a < x ∧ f a = a) ∧ (∃ b, x < b ∧ f b = b)

namespace Alphabet
variable {G : Type} [Group G] (A : Alphabet G)

abbrev Stream :=
  {x : Lex (ℕ → A.D) // ∃ n : ℕ, ∀ i : ℕ, n ≤ i → ofLex x i = A.mid}

abbrev atD (x : A.Stream) (i : ℕ) : A.D := ofLex x.val i

theorem lex {x y : A.Stream} :
    x < y ↔ ∃ k : ℕ, (∀ i : ℕ, i < k → A.atD x i = A.atD y i) ∧
        A.atD x k < A.atD y k := Iff.rfl

def fromFn (t : Σ n : ℕ, Fin n → A.D) : A.Stream :=
  ⟨toLex fun i => if hi : i < t.1 then t.2 ⟨i,hi⟩ else A.mid,
    t.1, fun _ hi => dite_eq_right (not_lt.mpr hi)⟩

theorem stream_countable : Countable A.Stream := by
  refine Function.Surjective.countable (f := A.fromFn) ?_
  intro x
  obtain ⟨n,hn⟩ := x.2
  refine ⟨⟨n,fun i => A.atD x i⟩,Subtype.ext (ofLex.injective ?_)⟩
  funext i
  change (if _ : i < n then A.atD x i else A.mid) = A.atD x i
  split
  · rfl
  · exact (hn _ (by omega)).symm

def const : A.Stream := ⟨toLex fun _ => A.mid,0, fun _ _ => rfl⟩

def send (g : G) (x : A.Stream) : A.Stream :=
  ⟨toLex fun i => A.act g (A.atD x i), by
    obtain ⟨n,hn⟩ := x.2
    refine ⟨n,fun i hi => ?_⟩
    change A.act g (ofLex x.val i) = _
    rw [hn _ hi, A.fix_mid]⟩

@[simp] theorem at_send (g : G) (x : A.Stream) (i : ℕ) :
    A.atD (A.send g x) i = A.act g (A.atD x i) := rfl

theorem send_one (x : A.Stream) : A.send 1 x = x := by
  exact Subtype.ext (ofLex.injective (funext fun i => act_one A.act (A.atD x i)))

theorem send_mul (g h : G) (x : A.Stream) :
    A.send (g*h) x = A.send g (A.send h x) :=
  Subtype.ext (ofLex.injective (funext fun i => act_mul A.act g h (A.atD x i)))

theorem send_strict (g : G) : StrictMono (A.send g) := by
  intro x y h
  obtain ⟨k,hk,lt⟩ := (A.lex).mp h
  refine (A.lex).mpr ⟨k, ?_, (A.act g).strictMono lt⟩
  intro i hi
  rw [at_send, at_send,hk _ hi]

def diag : Act G A.Stream :=
  MonoidHom.mk' (fun g => {
    toFun := A.send g
    invFun := A.send g⁻¹
    left_inv x := by rw [← send_mul, inv_mul_cancel,send_one]
    right_inv x := by rw [← send_mul, mul_inv_cancel,send_one]
    map_rel_iff' := (A.send_strict g).le_iff_le
  } : G → A.Stream ≃o A.Stream) (by
    intro a b
    apply OrderIso.ext
    exact funext (A.send_mul a b))

theorem at_diag (g : G) (x : A.Stream) (i : ℕ) :
    A.atD (A.diag g x) i = A.act g (A.atD x i) := rfl

theorem at_pow (g : G) (x : A.Stream) (n : ℤ) (i : ℕ) :
    A.atD ((A.diag g ^ n) x) i = A.act (g ^ n) (A.atD x i) := by
  rw [← map_zpow,at_diag]

theorem before {x y : A.Stream} (h : x < y) {k : ℕ}
    (hp : ∀ i, i < k → A.atD x i = A.atD y i) : A.atD x k ≤ A.atD y k := by
  obtain ⟨j,hj,lt⟩ := (A.lex).mp h
  rcases lt_trichotomy j k with H|H|H
  · exact ((hp _ H).not_lt lt).elim
  · subst j; exact lt.le
  · exact (hj _ H).le

/-- A comparison can be forced by a finite initial segment even when some
earlier digits have only a weak inequality. -/
theorem force {x y : A.Stream} {k : ℕ}
    (hp : ∀ i, i < k → A.atD x i ≤ A.atD y i) (lt : A.atD x k < A.atD y k) : x < y := by
  by_contra! h
  rcases h.eq_or_lt with e|h
  · subst y; exact lt.false
  obtain ⟨j,hj,hlt⟩ := (A.lex).mp h
  rcases lt_trichotomy j k with H|H|H
  · exact hlt.not_ge (hp _ H)
  · subst j; exact lt.asymm hlt
  · exact (hj _ H).symm.not_lt lt

theorem between (x y : A.Stream) (g : G) (h : ∀ n : ℤ, (A.diag g ^ n) x < y)
    (d : A.D) : ∃ z, x < z ∧ z < y ∧ cmp (A.diag g z) z = cmp (A.act g d) d := by
  have lt : x < y := by simpa using h 0
  obtain ⟨k,pre,hk⟩ := A.lex.mp lt
  have all : ∀ i : ℕ, i ≤ k → ∀ n : ℤ, A.act (g ^ n) (A.atD x i) ≤ A.atD y i ∧
      (i < k → A.act (g ^ n) (A.atD x i) = A.atD x i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have bound (n : ℤ) : A.act (g ^ n) (A.atD x i) ≤ A.atD y i := by
        rw [← at_pow]
        apply A.before (h n)
        intro j hj
        rw [at_pow, (ih j hj (by omega) n).2 (by omega),pre _ (by omega)]
      intro n
      refine ⟨bound n, fun hik => le_antisymm ((bound n).trans_eq (pre i hik).symm) ?_⟩
      have l := (bound (-n)).trans_eq (pre i hik).symm
      have w := (A.act (g ^ n)).monotone l
      rw [← act_mul, ← zpow_add, add_neg_cancel, zpow_zero,act_one] at w
      exact w
  obtain ⟨c,lc,cr,fc⟩ := A.gap g (A.atD x k) (A.atD y k) (fun n => (all k le_rfl n).1)
  obtain ⟨u,hu⟩ := x.2
  obtain ⟨v,hv⟩ := y.2
  let m := k+u+v+1
  have km : k < m := by unfold m; omega
  have xu : A.atD x m = A.mid := hu m (by unfold m; omega)
  have yv : A.atD y m = A.mid := hv m (by unfold m; omega)
  let b := if A.atD x k = c then A.hi else A.lo
  let z : A.Stream :=
    ⟨toLex fun i => if i < k then A.atD x i else if i = k then c else
      if i ≤ m then b else if i = m+1 then d else A.mid,
      m+2,fun i hi => by
        simp only [ofLex_toLex]
        simp [show ¬ i < k by omega,show i ≠ k by omega,show ¬i ≤ m by omega,show i ≠ m+1 by omega]⟩
  have zpre (i : ℕ) (hi : i < k) : A.atD z i = A.atD x i := by simp [z,atD,hi]
  have zk : A.atD z k = c := by simp [z,atD]
  have zb (i : ℕ) (hi : k < i) (hm : i ≤ m) : A.atD z i = b := by
    simp [z,atD,hi.not_gt,hi.ne',hm]
  have zd : A.atD z (m+1) = d := by
    simp [z,atD,show ¬m+1 < k by omega,show m+1 ≠ k by omega]
  refine ⟨z,?_,?_,?_⟩
  · rcases lc.eq_or_lt with q|q
    · apply A.force (k := m)
      · intro i hi
        rcases lt_trichotomy i k with w|w|w
        · exact (zpre _ w).symm.le
        · subst i; exact (lc.trans_eq zk.symm)
        · rw [zb i w hi.le, show b = A.hi by simp [b,q]]
          exact A.le_hi _
      · rw [xu,zb m km le_rfl,show b = A.hi by simp [b,q]]
        exact A.lt_hi
    · exact A.lex.mpr ⟨k,fun i hi => (zpre _ hi).symm,q.trans_eq zk.symm⟩
  · rcases cr.eq_or_lt with q|q
    · have qq : A.atD x k ≠ c := (hk.trans_eq q.symm).ne
      apply A.force (k := m)
      · intro i hi
        rcases lt_trichotomy i k with w|w|w
        · exact ((zpre _ w).trans (pre _ w)).le
        · subst i; exact (zk.trans q).le
        · rw [zb i w hi.le, show b = A.lo from if_neg qq]
          exact A.lo_le _
      · rw [yv,zb m km le_rfl,show b = A.lo from if_neg qq]
        exact A.lo_lt
    · exact A.lex.mpr ⟨k,fun i hi => (zpre _ hi).trans (pre _ hi),zk.trans_lt q⟩
  · have bf : A.act g b = b := by unfold b; split <;> [exact A.fix_hi g; exact A.fix_lo g]
    have beforeEq (i : ℕ) (hi : i < m+1) : A.atD (A.diag g z) i = A.atD z i := by
      rw [at_diag]
      rcases lt_trichotomy i k with h'|h'|h'
      · rw [zpre _ h']
        simpa using (all i h'.le 1).2 h'
      · subst i; rw [zk,fc]
      · rw [zb i h' (by omega),bf]
    rcases lt_trichotomy (A.act g d) d with h'|h'|h'
    · rw [(cmp_eq_lt_iff _ _).mpr h',cmp_eq_lt_iff]
      exact A.lex.mpr ⟨m+1,beforeEq,by rw [at_diag,zd]; exact h'⟩
    · rw [(cmp_eq_eq_iff _ _).mpr h',cmp_eq_eq_iff]
      refine Subtype.ext (ofLex.injective (funext fun i => ?_))
      change A.atD (A.diag g z) i = A.atD z i
      rcases lt_trichotomy i (m+1) with w|w|w
      · exact beforeEq _ w
      · subst i; rw [at_diag,zd,h']
      · have zm : A.atD z i = A.mid := by
          simp [z,atD,show ¬i < k by omega,show i ≠ k by omega,show ¬ i ≤ m by omega,w.ne']
        rw [at_diag,zm,A.fix_mid]
    · rw [(cmp_eq_gt_iff _ _).mpr h',cmp_eq_gt_iff]
      exact A.lex.mpr ⟨m+1,fun i h => (beforeEq i h).symm,by rw [at_diag,zd]; exact h'⟩

theorem rich (g : G) (hg : g ≠ 1) : Rich (A.diag g) := by
  intro x y h c
  obtain ⟨⟨p,hp⟩,⟨n,hn⟩⟩ := A.moves g hg
  cases c with
  | lt => simpa only [(cmp_eq_lt_iff _ _).mpr hn] using A.between x y g h n
  | eq => simpa only [A.fix_mid,cmp_self_eq_eq] using A.between x y g h A.mid
  | gt => simpa only [(cmp_eq_gt_iff _ _).mpr hp] using A.between x y g h p

def pad (d : A.D) (n : ℕ) : A.Stream :=
  ⟨toLex fun i => if i ≤ n then d else A.mid, n+1, fun i hi => if_neg (by omega)⟩

theorem pad_at (d : A.D) (n i : ℕ) (hi : i ≤ n) : A.atD (A.pad d n) i = d := if_pos hi

theorem pad_fix (d : A.D) (g : G) (h : A.act g d = d) (n : ℕ) :
    A.diag g (A.pad d n) = A.pad d n := by
  refine Subtype.ext (ofLex.injective (funext fun i => ?_))
  change A.act g (if i ≤ n then d else A.mid) = if i ≤ n then d else A.mid
  split <;> [exact h; exact A.fix_mid g]

theorem flanked (g : G) : Flanked (A.diag g) := by
  intro x
  obtain ⟨n,hn⟩ := x.2
  have hh : A.atD x n = A.mid := hn _ le_rfl
  refine ⟨⟨A.pad A.lo n,?_,A.pad_fix _ _ (A.fix_lo g) _⟩,
    ⟨A.pad A.hi n,?_,A.pad_fix _ _ (A.fix_hi g) _⟩⟩
  · exact A.force (k := n) (fun i hi => by rw [pad_at _ _ _ _ hi.le]; exact A.lo_le _)
      (by rw [pad_at _ _ _ _ le_rfl,hh]; exact A.lo_lt)
  · exact A.force (k := n) (fun i hi => by rw [pad_at _ _ _ _ hi.le]; exact A.le_hi _)
      (by rw [pad_at _ _ _ _ le_rfl,hh]; exact A.lt_hi)

theorem dense : DenselyOrdered A.Stream := by
  constructor
  intro x y h
  obtain ⟨z,l,r,_⟩ := A.between x y 1 (by simpa using h) A.mid
  exact ⟨z,l,r⟩

#print axioms rich
#print axioms flanked
end Alphabet
end K2180.Inflation
