import Caprace.Shortening
import Caprace.Forest

/-! Deterministic cuts at the marked letter of the maximal height trajectory. -/
noncomputable section

namespace Caprace.Spine
open scoped Classical
open Finset

variable {ι A Ω : Type*}

def bar (s : Signed ι) : Signed ι := (s.1,!s.2)

@[simp] theorem bar_bar (s : Signed ι) : bar (bar s) = s := by simp [bar]

@[simp] theorem bar_ne (s : Signed ι) : bar s ≠ s := by
  obtain ⟨i,b⟩ := s
  cases b <;> simp [bar]

def flipWord (u : List (Signed ι)) : List (Signed ι) := u.reverse.map bar

@[simp] theorem flip_length (u : List (Signed ι)) : (flipWord u).length = u.length :=
  by simp [flipWord]

theorem read_flip (p : ι → Equiv.Perm A) (u : List (Signed ι)) :
    readPerm p (flipWord u) = (readPerm p u).symm := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    obtain ⟨i,b⟩ := s
    rw [show flipWord ((i,b)::u) = flipWord u ++ [bar (i,b)] by simp [flipWord],
      readPerm_append, ih]
    cases b <;> rfl


theorem red_flip (u : List (Signed ι)) (h : Red u) : Red (flipWord u) := by
  rw [Red,flipWord,List.isChain_map,List.isChain_reverse]
  have hr : (fun (x y : Signed ι) => (bar y).1 = (bar x).1 → (bar y).2 = (bar x).2) =
      (fun x y : Signed ι => x.1=y.1 → x.2=y.2) := by
    funext x y
    obtain ⟨i,b⟩ := x
    obtain ⟨j,c⟩ := y
    cases b <;> cases c <;> simp [bar,eq_comm]
  rw [hr]
  exact h

/-- Input vertex v and output vertex u of the distinguished occurrence. -/
def post (p : ι → Equiv.Perm A) (z : Signed ι) (v : A) := oracle z.2 (p z.1) v

def retRed (z : Signed ι) (w : List (Signed ι)) := Red (z :: (w ++ [bar z]))
def hitRed (z : Signed ι) (w : List (Signed ι)) := Red (z :: (w ++ [z]))

theorem ret_ne_nil {z : Signed ι} {w : List (Signed ι)} (h : retRed z w) : w ≠ [] := by
  intro e
  subst w
  obtain ⟨i,b⟩ := z
  cases b <;> simp [retRed,Red,bar] at h

/-- An occurrence uses the same permutation address at the current depth.
Equality is tested at the input vertex of its positive edge. -/
def useAt (p : ι → Equiv.Perm A) (z : Signed ι) (v : A) (w : List (Signed ι)) (i : ℕ) : Prop :=
  ∃ (a b : List (Signed ι)) (e : Signed ι), w = a ++ e::b ∧ a.length = i ∧
    (e = z ∧ readPerm p a (post p z v) = v ∨
     e = bar z ∧ readPerm p a (post p z v) = post p z v)

theorem useAt_iff (p : ι → Equiv.Perm A) (z : Signed ι) (v : A)
    (a b : List (Signed ι)) (e : Signed ι) :
    useAt p z v (a ++ e::b) a.length ↔
      (e = z ∧ readPerm p a (post p z v) = v ∨
       e = bar z ∧ readPerm p a (post p z v) = post p z v) := by
  constructor
  · rintro ⟨a',b',e',hw,hl,h⟩
    obtain ⟨rfl,he⟩ := List.append_inj hw hl.symm
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact h
  · exact fun h => ⟨a,b,e,rfl,rfl,h⟩

theorem post_bar (p : ι → Equiv.Perm A) (z : Signed ι) (v : A) :
    post p (bar z) (post p z v) = v := by
  obtain ⟨i,b⟩ := z
  cases b <;> simp [post,bar]

theorem useAt_forward (p : ι → Equiv.Perm A) (z : Signed ι) (v : A)
    (a b : List (Signed ι)) (h : useAt p z v (a ++ z::b) a.length) :
    readPerm p a (post p z v) = v ∧
    readPerm p (a ++ z::b) (post p z v) = readPerm p b (post p z v) := by
  have hh := ((useAt_iff p z v a b z).mp h).resolve_right (fun t => bar_ne z t.1.symm)
  refine ⟨hh.2,?_⟩
  rw [readPerm_append, Equiv.trans_apply, hh.2]
  obtain ⟨i,c⟩ := z
  rfl

theorem useAt_backward (p : ι → Equiv.Perm A) (z : Signed ι) (v : A)
    (a b : List (Signed ι)) (h : useAt p z v (a ++ bar z::b) a.length) :
    readPerm p a (post p z v) = post p z v ∧
    readPerm p (a ++ bar z::b) (post p z v) = readPerm p b v := by
  have hh := ((useAt_iff p z v a b (bar z)).mp h).resolve_left (fun t => bar_ne z t.1)
  refine ⟨hh.2,?_⟩
  rw [readPerm_append, Equiv.trans_apply, hh.2]
  change readPerm p b (post p (bar z) (post p z v)) = _
  rw [post_bar]

theorem sandwich_split (z e f : Signed ι) (a b : List (Signed ι))
    (h : Red (z :: ((a ++ e::b) ++ [f]))) :
    Red (z :: (a ++ [e])) ∧ Red (e :: (b ++ [f])) := by
  have h₁ : Red ((z :: (a ++ [e])) ++ (b ++ [f])) := by simpa using h
  have h₂ : Red ((z :: a) ++ (e :: (b ++ [f]))) := by simpa using h
  exact ⟨List.IsChain.left_of_append h₁,List.IsChain.right_of_append h₂⟩

theorem sandwich_flip (z e : Signed ι) (b : List (Signed ι))
    (h : Red (e :: (b ++ [bar z]))) :
    Red (z :: (flipWord b ++ [bar e])) := by
  simpa [flipWord] using red_flip _ h

/-- A deterministic replacement test of bounded size. The replacement is
chosen from the word and cut position alone, before seeing the action. -/
def CutsTo (z : Signed ι) (returnLimit hitLimit : ℕ) (P : (ι → Equiv.Perm A) → A → Prop) : Prop :=
  (∃ a, retRed z a ∧ a.length ≤ returnLimit ∧
    ∀ p v, P p v → readPerm p a (post p z v) = post p z v) ∨
  (∃ a, hitRed z a ∧ a.length ≤ hitLimit ∧
    ∀ p v, P p v → readPerm p a (post p z v) = v) ∨
  ∀ p v, ¬ P p v

theorem ret_cut (z : Signed ι) (w : List (Signed ι)) (i j : ℕ)
    (h : retRed z w) (hl : w.length ≤ j) :
    CutsTo (A := A) z (j / 2) (j / 2) (fun p v =>
      useAt p z v w i ∧ readPerm p w (post p z v) = post p z v) := by
  by_cases he : ∃ (p : ι → Equiv.Perm A) (v : A), useAt p z v w i
  · obtain ⟨p,v,a,b,e,rfl,rfl,ha⟩ := he
    obtain ⟨hlf,hrt⟩ := sandwich_split z e (bar z) a b h
    simp only [List.length_append,List.length_cons] at hl
    rcases ha with ⟨ha,_⟩ | ⟨ha,_⟩ <;> subst e
    · by_cases hsmall : a.length ≤ j/2
      · exact Or.inr (Or.inl ⟨a,hlf,hsmall,fun q y hh => (useAt_forward q z y a b hh.1).1⟩)
      · refine Or.inl ⟨flipWord b,sandwich_flip z z b hrt,by rw [flip_length];omega,?_⟩
        intro q y hh
        rw [read_flip]
        apply (readPerm q b).symm_apply_eq.mpr
        exact hh.2.symm.trans (useAt_forward q z y a b hh.1).2
    · by_cases hsmall : a.length ≤ j/2
      · exact Or.inl ⟨a,hlf,hsmall,fun q y hh => (useAt_backward q z y a b hh.1).1⟩
      · have hf : hitRed z (flipWord b) := by
          simpa [hitRed] using sandwich_flip z (bar z) b hrt
        refine Or.inr (Or.inl ⟨flipWord b,hf,by rw [flip_length];omega,?_⟩)
        intro q y hh
        rw [read_flip]
        apply (readPerm q b).symm_apply_eq.mpr
        exact hh.2.symm.trans (useAt_backward q z y a b hh.1).2
  · exact Or.inr (Or.inr (fun p v h => he ⟨p,v,h.1⟩))

theorem hit_cut (z : Signed ι) (w : List (Signed ι)) (i j : ℕ)
    (h : hitRed z w) (hl : w.length ≤ j) :
    CutsTo (A := A) z (j-1) (j/2) (fun p v =>
      useAt p z v w i ∧ readPerm p w (post p z v) = v) := by
  by_cases he : ∃ (p : ι → Equiv.Perm A) (v : A), useAt p z v w i
  · obtain ⟨p,v,a,b,e,rfl,rfl,ha⟩ := he
    obtain ⟨hlf,hrt⟩ := sandwich_split z e z a b h
    simp only [List.length_append,List.length_cons] at hl
    rcases ha with ⟨ha,_⟩ | ⟨ha,_⟩ <;> subst e
    · by_cases hsmall : a.length ≤ j/2
      · exact Or.inr (Or.inl ⟨a,hlf,hsmall,fun q y hh => (useAt_forward q z y a b hh.1).1⟩)
      · refine Or.inr (Or.inl ⟨b,hrt,by omega,?_⟩)
        exact fun q y hh => (useAt_forward q z y a b hh.1).2.symm.trans hh.2
    · exact Or.inl ⟨a,hlf,by omega,fun q y hh => (useAt_backward q z y a b hh.1).1⟩
  · exact Or.inr (Or.inr (fun p v h => he ⟨p,v,h.1⟩))


/-- For the original suffix the prescribed target need not be used. -/
theorem end_cut (z : Signed ι) (w : List (Signed ι)) (i j : ℕ)
    (h : Red (z :: w)) (hl : w.length ≤ j) :
    CutsTo (A := A) z j j (fun p v => useAt p z v w i) := by
  by_cases he : ∃ (p : ι → Equiv.Perm A) (v : A), useAt p z v w i
  · obtain ⟨p,v,a,b,e,rfl,rfl,ha⟩ := he
    have hh : Red (z :: (a ++ [e])) := by
      have h₁ : Red ((z :: (a ++ [e])) ++ b) := by simpa using h
      exact List.IsChain.left_of_append h₁
    simp only [List.length_append,List.length_cons] at hl
    rcases ha with ⟨ha,_⟩ | ⟨ha,_⟩ <;> subst e
    · exact Or.inr (Or.inl ⟨a,hh,by omega,fun q y h' => (useAt_forward q z y a b h').1⟩)
    · exact Or.inl ⟨a,hh,by omega,fun q y h' => (useAt_backward q z y a b h').1⟩
  · exact Or.inr (Or.inr (fun p v h => he ⟨p,v,h⟩))

inductive Kind where
  | ret
  | hit
  | finalTarget
  deriving DecidableEq

structure Model (Ω ι : Type*) where
  width : ℕ → ℕ
  law : (t : ℕ) → Ω → ι → Equiv.Perm (Ray width t)
  z : Signed ι
  pre : (t : ℕ) → Ω → Ray width t
  tgt : (t : ℕ) → Ω → Ray width t
  good : ℕ → Ω → Prop

namespace Model
open Rates Shortening

variable (M : Model Ω ι)

def out (t : ℕ) (ω : Ω) := post (M.law t ω) M.z (M.pre t ω)

def goal (b : Kind) (t : ℕ) (ω : Ω) : Ray M.width t :=
  match b with
  | .ret => M.out t ω
  | .hit => M.pre t ω
  | .finalTarget => M.tgt t ω

def event (b : Kind) (w : List (Signed ι)) (t : ℕ) (ω : Ω) : Prop :=
  M.good t ω ∧ readPerm (M.law t ω) w (M.out t ω) = M.goal b t ω

def uses (w : List (Signed ι)) (t : ℕ) (ω : Ω) : Prop :=
  ∃ i, useAt (M.law t ω) M.z (M.pre t ω) w i

def testP : Test Ω := fun j t E =>
  ∃ w, retRed M.z w ∧ w.length ≤ j ∧ E = M.event .ret w t

def testT : Test Ω := fun j t E =>
  ∃ w, hitRed M.z w ∧ w.length ≤ j ∧ E = M.event .hit w t

def allowed (b : Kind) (w : List (Signed ι)) : Prop :=
  match b with
  | .ret => retRed M.z w
  | .hit => hitRed M.z w
  | .finalTarget => Red (M.z :: w)

def price (d N : ℕ) (b : Kind) : ℝ := if b = .ret then G d N else 1
def rate (d : ℕ) (b : Kind) : ℝ := if b = .ret then ρ d else (q d)⁻¹

/-- The clean interval estimates and restart estimates. These will be
supplied separately by the reference-forest change of variables. -/
structure Intervals [Fintype Ω] (d N : ℕ) : Prop where
  clean : ∀ b w, M.allowed b w → w.length ≤ N → ∀ k ≤ N,
    uProb (fun ω => M.event b w k ω ∧ ∀ t < k, ¬ M.uses w t ω) ≤ price d N b * rate d b ^ k
  restart : ∀ b w, M.allowed b w → w.length ≤ N → ∀ k ≤ N, ∀ t < k,
    uProb (fun ω => M.event b w k ω ∧ M.uses w t ω ∧
      ∀ u, t < u → u < k → ¬ M.uses w u ω) ≤
      uProb (fun ω => M.event b w t ω ∧ M.uses w t ω) * (price d N b * rate d b ^ (k-1-t))

theorem exists_test (b : Kind) (w : List (Signed ι)) (t i r s : ℕ)
    (h : CutsTo (A := Ray M.width t) M.z r s (fun p v =>
      useAt p M.z v w i ∧
      (b = .ret → readPerm p w (post p M.z v) = post p M.z v) ∧
      (b = .hit → readPerm p w (post p M.z v) = v))) :
    ∃ E, (M.testP r t E ∨ M.testT s t E ∨ ∀ ω, ¬E ω) ∧
      ∀ ω, M.event b w t ω → useAt (M.law t ω) M.z (M.pre t ω) w i → E ω := by
  have haux : ∀ ω, M.event b w t ω → useAt (M.law t ω) M.z (M.pre t ω) w i →
      useAt (M.law t ω) M.z (M.pre t ω) w i ∧
      (b = .ret → readPerm (M.law t ω) w (M.out t ω) = M.out t ω) ∧
      (b = .hit → readPerm (M.law t ω) w (M.out t ω) = M.pre t ω) := by
    intro ω he hu
    exact ⟨hu,fun hb => by subst b; exact he.2,fun hb => by subst b; exact he.2⟩
  rcases h with ⟨a,hr,hl,hm⟩ | ⟨a,hr,hl,hm⟩ | hm
  · exact ⟨M.event .ret a t,Or.inl ⟨a,hr,hl,rfl⟩,
      fun ω he hu => ⟨he.1,hm _ _ (haux ω he hu)⟩⟩
  · exact ⟨M.event .hit a t,Or.inr (Or.inl ⟨a,hr,hl,rfl⟩),
      fun ω he hu => ⟨he.1,hm _ _ (haux ω he hu)⟩⟩
  · exact ⟨fun _ => False,Or.inr (Or.inr (fun _ => id)),
      fun ω he hu => hm _ _ (haux ω he hu)⟩

variable [Fintype Ω] {d N : ℕ}

theorem split_of_cuts (hd : 401 ≤ d) (hints : M.Intervals d N)
    (b : Kind) (w : List (Signed ι)) (hw : M.allowed b w) (hn : w.length ≤ N)
    (k : ℕ) (hk : k ≤ N) (r s : ℕ)
    (h : ∀ i t, CutsTo (A := Ray M.width t) M.z r s (fun p v =>
      useAt p M.z v w i ∧
      (b = .ret → readPerm p w (post p M.z v) = post p M.z v) ∧
      (b = .hit → readPerm p w (post p M.z v) = v))) :
    Split (M.event b w k) N k (price d N b) (rate d b) (M.testP r) (M.testT s) := by
  refine ⟨M.uses w,hints.clean b w hw hn k hk,?_⟩
  intro t ht
  choose E hv hs using (fun i : Fin N => M.exists_test b w t i.val r s (h i.val t))
  have hprice : 0 ≤ price d N b := by
    unfold price
    split
    · exact G_nonneg hd N
    · exact zero_le_one
  have hrate : 0 ≤ rate d b := by
    unfold rate
    split
    · exact (ρ_pos hd).le
    · exact (inv_pos.mpr (q_pos hd)).le
  refine ⟨E,hv,(hints.restart b w hw hn k hk t ht).trans
    (mul_le_mul_of_nonneg_right (uProb_mono ?_) (by positivity))⟩
  rintro ω ⟨he,i,hi⟩
  have hlt : i < N := by
    obtain ⟨u,v,e,h₁,h₂,_⟩ := hi
    rw [h₁,List.length_append,List.length_cons] at hn
    omega
  exact ⟨⟨i,hlt⟩,hs _ ω he hi⟩

theorem system (hd : 401 ≤ d) (hints : M.Intervals d N) :
    System d N M.testP M.testT where
  ret_zero := by
    rintro k _ E ⟨w,hw,hl,_⟩
    exact (ret_ne_nil hw (List.length_eq_zero_iff.mp (by omega))).elim
  hit_zero := by
    rintro k hk E ⟨w,hw,hl,rfl⟩
    have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    have hh := hints.clean .hit [] hw (by simp) k hk
    simpa [uses,useAt,price,rate] using hh
  ret_step := by
    rintro j _ hj k hk E ⟨w,hw,hl,rfl⟩
    apply M.split_of_cuts hd hints .ret w hw (hl.trans hj) k hk (j/2) (j/2)
    intro i t
    simpa using (ret_cut (A := Ray M.width t) M.z w i j hw hl)
  hit_step := by
    rintro j _ hj k hk E ⟨w,hw,hl,rfl⟩
    apply M.split_of_cuts hd hints .hit w hw (hl.trans hj) k hk (j-1) (j/2)
    intro i t
    simpa using (hit_cut (A := Ray M.width t) M.z w i j hw hl)

theorem bound (hd : 401 ≤ d) (hints : M.Intervals d N)
    (w : List (Signed ι)) (hw : Red (M.z :: w)) (hn : w.length ≤ N)
    (k : ℕ) (hk : k ≤ N) :
    uProb (M.event .finalTarget w k) ≤ pref d N * σ d ^ k := by
  apply (M.system hd hints).bound hd hk
  apply M.split_of_cuts hd hints .finalTarget w hw hn k hk N N
  intro i t
  simpa using (end_cut (A := Ray M.width t) M.z w i N hw hn)
end Model

end Caprace.Spine
