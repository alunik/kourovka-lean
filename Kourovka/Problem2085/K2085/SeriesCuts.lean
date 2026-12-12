import K2085.Basic

set_option autoImplicit false
noncomputable section
namespace K2085.Series
variable {α : Type} {w : Word α}

section Rotation
open scoped Fin.NatCast

theorem next_pow [NeZero w.length] (i : Phase w) (n : ℕ) :
    (nxt w ^ n) i = i + (n : Phase w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
    exact finRotate_apply _

theorem reaches (i j : Phase w) : ∃ n : ℕ, (nxt w ^ n) i = j := by
  let : NeZero w.length := i.neZero
  refine ⟨(j-i).val, ?_⟩
  rw [next_pow, Fin.cast_val_eq_self, add_comm, sub_add_cancel]

end Rotation

theorem rhs_prev (i : Phase w) : lhs w i = bar (rhs w ((nxt w).symm i)) := rfl

@[simp] theorem lhs_nxt (i : Phase w) : lhs w (nxt w i) = bar (rhs w i) := by
  simp [rhs_prev]

theorem not_bar (d : Letter α) : d ≠ bar d := by
  rcases d with ⟨a,b⟩
  cases b <;> simp [bar]

def Inc (d : Letter α) (i : Phase w) := lhs w i = d ∨ rhs w i = d

def Cross (c : Letter α → Bool) (i : Phase w) := c (lhs w i) ≠ c (rhs w i)

def Same (i j : Phase w) : Prop :=
  i = j ∨ ∃ c : Letter α → Bool, ∀ k : Phase w, Cross c k ↔ k = i ∨ k = j

theorem inc_le (d : Letter α) : Set.ncard {i : Phase w | Inc d i} ≤ occ w d.1 := by
  classical
  let f : Phase w → Phase w := fun i => if rhs w i = d then i else (nxt w).symm i
  have edge (i : Phase w) (hi : Inc d i) :
      (rhs w (f i) = d ∧ f i = i) ∨ (rhs w (f i) = bar d ∧ f i = (nxt w).symm i) := by
    by_cases e : rhs w i = d
    · exact Or.inl (by simp [f,e])
    · have h := Or.resolve_right hi e
      rw [rhs_prev] at h
      have eq : f i = (nxt w).symm i := ite_eq_right e
      refine Or.inr ⟨?_,eq⟩
      rw [eq,← h,bar_bar]
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · intro i hi
    change (rhs w (f i)).1 = d.1
    rcases edge i hi with ⟨h,_⟩ | ⟨h,_⟩
    · rw [h]
    · rw [h]; rfl
  · intro i hi j hj h
    have h' := congrArg (rhs w) h
    rcases edge i hi with ⟨ei,fi⟩ | ⟨ei,fi⟩ <;>
      rcases edge j hj with ⟨ej,fj⟩ | ⟨ej,fj⟩
    · exact fi.symm.trans (h.trans fj)
    · exact (not_bar d (ei.symm.trans (h'.trans ej))).elim
    · exact (not_bar d (ej.symm.trans (h'.symm.trans ei))).elim
    · exact (nxt w).symm.injective (fi.symm.trans (h.trans fj))

open scoped Classical in
theorem inc_eq (hm : MinimalCuts w) (d : Letter α) :
    {i : Phase w | Cross (fun x => decide (x = d)) i} = {i : Phase w | Inc d i} := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · intro i hi
    by_contra h
    have he : lhs w i ≠ d ∧ rhs w i ≠ d := not_or.mp h
    change Cross (fun x => decide (x = d)) i at hi
    exact hi (by simp [he.1,he.2])
  · exact (inc_le d).trans (hm d (fun x => decide (x = d)) (by simp [(not_bar d).symm]))

theorem turn_ne (hm : MinimalCuts w) (i : Phase w) : lhs w i ≠ rhs w i := by
  classical
  have h : i ∈ {j : Phase w | Inc (lhs w i) j} := Or.inl rfl
  rw [← inc_eq hm] at h
  change Cross (fun x => decide (x = lhs w i)) i at h
  exact fun he => h (congrArg (fun x => decide (x = lhs w i)) he)

theorem no_one (hm : MinimalCuts w) (hd : ∀ a, 2 ≤ occ w a)
    (c : Letter α → Bool) (i : Phase w) (hi : Cross c i)
    (hu : ∀ j : Phase w, Cross c j → j = i) : False := by
  have hbar (d : Letter α) : c d = c (bar d) := by
    by_contra h
    have le : occ w d.1 ≤ Set.ncard ({i} : Set (Phase w)) :=
      (hm d c h).trans (Set.ncard_le_ncard (fun j hj => hu j hj))
    rw [Set.ncard_singleton] at le
    have := hd d.1
    omega
  have he (n : ℕ) : c (rhs w ((nxt w ^ n) i)) = c (rhs w i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases e : nxt w ((nxt w ^ n) i) = i
      · rw [e]
      have eq : c (lhs w (nxt w ((nxt w ^ n) i))) =
          c (rhs w (nxt w ((nxt w ^ n) i))) := by
        by_contra h
        exact e (hu _ h)
      rw [lhs_nxt, ← hbar, ih] at eq
      exact eq.symm
  obtain ⟨n,e⟩ := reaches i ((nxt w).symm i)
  apply hi
  rw [rhs_prev, ← hbar, ← e, he]

theorem xor_iff (c b : Letter α → Bool) (i : Phase w) :
    Cross (fun x => xor (c x) (b x)) i ↔ ¬(Cross c i ↔ Cross b i) := by
  simp only [Cross]
  cases c (lhs w i) <;> cases c (rhs w i) <;>
    cases b (lhs w i) <;> cases b (rhs w i) <;> decide

theorem same_symm {i j : Phase w} (h : Same i j) : Same j i := by
  rcases h with rfl | ⟨c,hc⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c, fun k => (hc k).trans or_comm⟩

theorem same_trans {i j k : Phase w} (h : Same i j) (g : Same j k) : Same i k := by
  by_cases hij : i = j
  · exact hij.symm ▸ g
  by_cases hjk : j = k
  · exact hjk ▸ h
  by_cases hik : i = k
  · exact Or.inl hik
  obtain ⟨c,hc⟩ := Or.resolve_left h hij
  obtain ⟨b,hb⟩ := Or.resolve_left g hjk
  right
  refine ⟨fun x => xor (c x) (b x), fun t => ?_⟩
  rw [xor_iff, hc, hb]
  grind

theorem bound_two (d : Letter α) (hm : MinimalCuts w)
    {c : Letter α → Bool} {i j : Phase w}
    (hc : ∀ k : Phase w, Cross c k → k = i ∨ k = j) (hs : c d ≠ c (bar d)) :
    occ w d.1 ≤ 2 := by
  have le : occ w d.1 ≤ Set.ncard ({i,j} : Set (Phase w)) :=
    (hm d c hs).trans (Set.ncard_le_ncard (fun k hk => hc k hk))
  exact le.trans ((Set.ncard_insert_le i ({j} : Set (Phase w))).trans (by simp))

theorem same_inc_two (hm : MinimalCuts w) (d : Letter α) {i j : Phase w}
    (hi : Inc d i) (hj : Inc d j) (hd : occ w d.1 ≤ 2) : Same i j := by
  classical
  by_cases he : i = j
  · exact Or.inl he
  have sub : ({i,j} : Set (Phase w)) ⊆ {k | Inc d k} := by
    intro k hk
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  have e := Set.eq_of_subset_of_ncard_le sub
    ((inc_le d).trans (hd.trans (Set.ncard_pair he).symm.le))
  refine Or.inr ⟨fun x => decide (x = d), fun k => ?_⟩
  exact Set.ext_iff.mp ((inc_eq hm d).trans e.symm) k

theorem flip_iff (c : Letter α → Bool) (d : Letter α) (i : Phase w) [DecidableEq α] :
    Cross (fun x => if x = d then !c x else c x) i ↔
      ¬(Cross c i ↔ (lhs w i = d ↔ rhs w i ≠ d)) := by
  simp only [Cross]
  cases c (lhs w i) <;> cases c (rhs w i) <;>
    by_cases h : lhs w i = d <;> by_cases g : rhs w i = d <;> simp [h,g]

theorem same_inc_big (hm : MinimalCuts w) (d : Letter α) {i j : Phase w}
    (hi : Inc d i) (hj : Inc d j) (hd : 2 < occ w d.1) (hs : Same i j) : i = j := by
  classical
  by_contra ne
  obtain ⟨c,hc⟩ := Or.resolve_left hs ne
  have he : c d = c (bar d) := by
    by_contra h
    exact hd.not_ge (bound_two d hm (fun k => (hc k).mp) h)
  let f := fun x => if x = d then !c x else c x
  have hf : f d ≠ f (bar d) := by simp [f, (not_bar d).symm, he]
  have sub : {k : Phase w | Cross f k} ⊂ {k : Phase w | Inc d k} := by
    constructor
    · intro k hk
      change Cross f k at hk
      change Inc d k
      have := (flip_iff c d k).mp hk
      rw [hc] at this
      unfold Inc at *
      grind
    · intro h
      have hh := (flip_iff c d i).mp (h hi)
      rw [hc] at hh
      have := turn_ne hm i
      unfold Inc at hi
      grind
  exact (Set.ncard_lt_ncard sub).not_ge ((inc_le d).trans (hm d f hf))


/-- Each two-element cut through s lets us toggle one of its other members.
    Minimize the number of such other crossings. -/
theorem normalize (hm : MinimalCuts w) (d : Letter α) (s : Phase w)
    (c : Letter α → Bool) :
    ∃ b : Letter α → Bool,
      (∀ k : Phase w, ¬Same s k → (Cross b k ↔ Cross c k)) ∧
      (2 < occ w d.1 → c d ≠ c (bar d) → b d ≠ b (bar d)) ∧
      ∀ k : Phase w, Same s k → Cross b k → k = s := by
  classical
  let Bad := fun b : Letter α → Bool => {k : Phase w | Same s k ∧ k ≠ s ∧ Cross b k}
  let P := fun b : Letter α → Bool =>
    (∀ k : Phase w, ¬Same s k → (Cross b k ↔ Cross c k)) ∧
    (2 < occ w d.1 → c d ≠ c (bar d) → b d ≠ b (bar d))
  have ex : ∃ n : ℕ, ∃ b, P b ∧ (Bad b).ncard = n :=
    ⟨_, c, ⟨fun _ _ => Iff.rfl, fun _ h => h⟩, rfl⟩
  obtain ⟨b,hb,hn⟩ := Nat.find_spec ex
  refine ⟨b, hb.1, hb.2, ?_⟩
  intro i hi ei
  by_contra ne
  obtain ⟨a,ha⟩ := Or.resolve_left hi (Ne.symm ne)
  let f := fun x => xor (b x) (a x)
  have ef (k : Phase w) : Cross f k ↔ ¬(Cross b k ↔ k = s ∨ k = i) := by
    rw [← ha]
    exact xor_iff b a k
  have hf : P f := by
    constructor
    · intro k hk
      have hs : k ≠ s := by rintro rfl; exact hk (Or.inl rfl)
      have ht : k ≠ i := by rintro rfl; exact hk hi
      rw [ef, hb.1 k hk]
      simp [hs,ht]
    · intro big hcd
      have he : a d = a (bar d) := by
        by_contra h
        exact big.not_ge (bound_two d hm (fun k => (ha k).mp) h)
      have h := hb.2 big hcd
      unfold f
      rw [he]
      have aux (x y z : Bool) : x ≠ y → xor x z ≠ xor y z := by
        cases x <;> cases y <;> cases z <;> decide
      exact aux _ _ _ h
  have sub : Bad f ⊂ Bad b := by
    constructor
    · intro k hk
      obtain ⟨hs,ht,hk⟩ := hk
      rw [ef] at hk
      refine ⟨hs, ht, ?_⟩
      by_cases hki : k = i
      · exact hki.symm ▸ ei
      · by_contra h
        exact hk (by simp [h,ht,hki])
    · intro h
      have he : Cross f i := (h (show i ∈ Bad b from ⟨hi,ne,ei⟩)).2.2
      exact (ef i).mp he (by simp [ei])
  have lt := Set.ncard_lt_ncard sub
  rw [hn] at lt
  exact (Nat.find_min ex lt) ⟨f,hf,rfl⟩

theorem noBridge_del (hm : MinimalCuts w) (hd : ∀ a, 2 ≤ occ w a) (s : Phase w) :
    NoBridge w (fun k => ¬Same s k) := by
  intro c i hi ei
  by_contra h
  obtain ⟨b,hb,_,hbad⟩ := normalize hm (rhs w s) s c
  have bi := (hb i hi).mpr ei
  have hu (k : Phase w) (hk : Cross b k) : k = s ∨ k = i := by
    by_cases e : Same s k
    · exact Or.inl (hbad k e hk)
    · exact Or.inr (by by_contra ne; exact h ⟨k,e,ne,(hb k e).mp hk⟩)
  by_cases bs : Cross b s
  · exact hi (Or.inr ⟨b, fun k => ⟨hu k, by rintro (rfl|rfl) <;> assumption⟩⟩)
  exact no_one hm hd b i bi (fun k hk => (hu k hk).resolve_left
    (fun e => bs (e ▸ hk)))

theorem noCut_del (hm : MinimalCuts w) (hd : ∀ a, 2 ≤ occ w a) (s : Phase w) :
    NoCut w (fun k => ¬Same s k) := by
  classical
  intro d c h
  let b := c (bar d)
  let f := fun x => if x = d then b else c x
  let g := fun x => if x = d then !b else c x
  have hinc (k : Phase w) (hk : ¬Same s k) (e : Cross f k ∨ Cross g k) : Inc d k := by
    by_contra hn
    have hl : lhs w k ≠ d ∧ rhs w k ≠ d := not_or.mp hn
    have he := h k hk hl.1 hl.2
    rcases e with e|e <;> exact e (by simp [f,g,hl.1,hl.2,he])
  have opp (i : Phase w) (hi : Cross f i) (it : Inc d i) : ¬Cross g i := by
    have e := turn_ne hm i
    unfold Cross f at hi
    unfold Cross g
    unfold Inc at it
    cases hb : c (bar d) <;> grind

  by_contra hbad
  have forced (t : Bool) : ∃ k : Phase w, ¬ Same s k ∧
      Cross (fun x => if x = d then t else c x) k := by
    by_contra bad
    apply hbad
    refine ⟨t, fun k hk => ?_⟩
    have e : (if lhs w k = d then t else c (lhs w k)) =
        (if rhs w k = d then t else c (rhs w k)) := by
      by_contra e
      exact bad ⟨k,hk,e⟩
    have ne := turn_ne hm k
    grind
  obtain ⟨i,hi,ef⟩ := forced b
  change Cross f i at ef
  obtain ⟨j,hj,ne,ej⟩ := noBridge_del hm hd s f i hi ef
  have it := hinc i hi (Or.inl ef)
  have jt := hinc j hj (Or.inl ej)
  let I := {k : Phase w | Inc d k}
  have sub' : ({j,i} : Set (Phase w)) ⊆ I := by
    intro k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl|rfl
    · exact jt
    · exact it
  have inc : I.ncard ≤ occ w d.1 := inc_le d
  have big : 2 < occ w d.1 := by
    obtain ⟨k,hk,eg⟩ := forced (!b)
    change Cross g k at eg
    have strict : ({j,i} : Set (Phase w)) ⊂ I := by
      refine ⟨sub',fun h' => ?_⟩
      have mem := h' (show k ∈ I from hinc _ hk (Or.inr eg))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at mem
      rcases mem with rfl|rfl
      · exact opp _ ej jt eg
      · exact opp _ ef it eg
    have lt := (Set.ncard_lt_ncard strict).trans_le inc
    rwa [Set.ncard_pair ne] at lt
  obtain ⟨a,ha,ha',hu⟩ := normalize hm d s g
  have ed : a d ≠ a (bar d) :=
    ha' big (by simp [g, (not_bar d).symm, b])
  have sub : {k : Phase w | Cross a k} ⊆ insert s (I \ ({j,i} : Set (Phase w))) := by
    intro k hk
    by_cases e : Same s k
    · exact Or.inl (hu k e hk)
    have eg := (ha k e).mp hk
    apply Set.mem_insert_of_mem
    refine ⟨hinc _ e (Or.inr eg), ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl|rfl)
    · exact opp _ ej jt eg
    · exact opp _ ef it eg
  have hcard := Set.ncard_sdiff_add_ncard_of_subset sub'
  rw [Set.ncard_pair ne] at hcard
  have le := ((hm d a ed).trans (Set.ncard_le_ncard sub)).trans (Set.ncard_insert_le _ _)
  omega

end K2085.Series

namespace K2085
open Series
variable {α : Type}

theorem full_good (w : Word α) (_hne : w ≠ []) (_hcy : FreeGroup.IsCyclicallyReduced w)
    (hmin : MinimalCuts w) (hdeg : ∀ a : α, 2 ≤ occ w a) : Good w (fun _ => True) := by
  classical
  constructor
  · intro c i _ hi
    by_contra h
    exact no_one hmin hdeg c i hi
      (fun j hj => by by_contra ne; exact h ⟨j,trivial,ne,hj⟩)
  · intro d c h
    let b := c (bar d)
    let g := fun x => if x = d then !b else c x
    have eg : g d ≠ g (bar d) := by simp [g, (not_bar d).symm, b]
    have sub : {k : Phase w | Cross g k} ⊆ {k : Phase w | Inc d k} := by
      intro k hk
      by_contra hn
      have hl : lhs w k ≠ d ∧ rhs w k ≠ d := not_or.mp hn
      exact hk (by simp [g,hl.1,hl.2,h k trivial hl.1 hl.2])
    have eq := Set.eq_of_subset_of_ncard_le sub ((inc_le d).trans (hmin d g eg))
    refine ⟨b, fun i _ => ?_⟩
    have hiff : Cross g i ↔ Inc d i := Set.ext_iff.mp eq i
    have ne := turn_ne hmin i
    unfold Cross g Inc at hiff
    grind
end K2085
