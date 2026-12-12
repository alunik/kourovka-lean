import Caprace.Regularity
import Caprace.Moment

/-! Independent symbol permutations, conjugation averaging, and the tower estimate. -/

namespace Caprace
noncomputable section
open scoped Classical
open Finset

variable {ι A : Type*}

/-- The alphabet records inversion by its Boolean second coordinate. -/
abbrev Signed (ι : Type*) := ι × Bool

def readPerm (p : ι → Equiv.Perm A) : List (Signed ι) → Equiv.Perm A
  | [] => Equiv.refl A
  | (i, b) :: w => (oracle b (p i)).trans (readPerm p w)

@[simp] theorem readPerm_append (p : ι → Equiv.Perm A) (u v : List (Signed ι)) :
    readPerm p (u ++ v) = (readPerm p u).trans (readPerm p v) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rcases a with ⟨i,b⟩
    simp only [List.cons_append, readPerm, ih]
    rfl

def Avoid (i : ι) (u : List (Signed ι)) : Prop := i ∉ u.map Prod.fst

theorem readPerm_update [DecidableEq ι] (p : ι → Equiv.Perm A)
    (i : ι) (q : Equiv.Perm A) (u : List (Signed ι)) (hu : Avoid i u) :
    readPerm (Function.update p i q) u = readPerm p u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rcases a with ⟨j,b⟩
    have hj : j ≠ i := by
      intro e
      subst j
      exact hu (by simp)
    have ht : Avoid i u := fun h => hu (by simp [h])
    simp [readPerm, Function.update_of_ne hj, ih ht]

section Uniform
variable [DecidableEq ι] [Fintype ι] [DecidableEq A] [Fintype A]

def resampleEquiv (i : ι) :
    Equiv.Perm ((ι → Equiv.Perm A) × Equiv.Perm A) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

/-- Replacing one label by an independent uniform permutation preserves the law. -/
theorem uProb_resample (i : ι) (P : (ι → Equiv.Perm A) → Prop) :
    uProb P = uMean (fun p => uProb (fun q => P (Function.update p i q))) := by
  rw [← uProb_first (R := Equiv.Perm A) P,
      ← uProb_equiv (resampleEquiv i), uProb_prod]
  rfl

theorem uProb_oracle_expectation (b : Bool) (x : A) (P : A → Prop) :
    uProb (fun p : Equiv.Perm A => P (oracle b p x)) ≤ uProb P := by
  rw [← uProb_fibers (fun p : Equiv.Perm A => oracle b p x)]
  unfold uProb
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : P t
  · rw [ite_eq_left ht]
    exact (uProb_mono (fun p h => h.1)).trans (oracle_query_sharp b x t)
  · rw [ite_eq_right ht, zero_div]
    have he : (fun p : Equiv.Perm A => oracle b p x = t ∧ P (oracle b p x)) = fun _ => False := by
      funext p
      simp only [eq_iff_iff, iff_false]
      exact fun h => ht (h.1 ▸ h.2)
    change uProb _ ≤ _
    rw [he]
    simp [uProb]

theorem word_single (x y : A) (i : ι) (a : Bool) (u v : List (Signed ι))
    (hu : Avoid i u) (hv : Avoid i v) :
    uProb (fun p : ι → Equiv.Perm A => readPerm p (u ++ (i,a) :: v) x = y)
      ≤ 1 / (Fintype.card A : ℝ) := by
  rw [uProb_resample i, ← uMean_const (Ω := ι → Equiv.Perm A) (1 / (Fintype.card A : ℝ))]
  apply uMean_mono
  intro p
  refine (uProb_mono ?_).trans (oracle_query_sharp a (readPerm p u x) ((readPerm p v).symm y))
  intro q he
  apply (readPerm p v).eq_symm_apply.mpr
  simpa only [readPerm_append, readPerm, readPerm_update _ _ _ _ hu,
    readPerm_update _ _ _ _ hv, Equiv.trans_apply, Function.update_self] using he



theorem word_triple (x y : A) (i : ι) (a b c : Bool) (u v w z : List (Signed ι))
    (hu : Avoid i u) (hv : Avoid i v) (hw : Avoid i w) (hz : Avoid i z)
    (hd : 2 < Fintype.card A) :
    uProb (fun p : ι → Equiv.Perm A =>
      readPerm p (u ++ (i,a) :: (v ++ (i,b) :: (w ++ (i,c) :: z))) x = y)
      ≤ 10 / ((Fintype.card A : ℝ) - 2) := by
  rw [uProb_resample i, ← uMean_const (Ω := ι → Equiv.Perm A) (10 / ((Fintype.card A : ℝ) - 2))]
  apply uMean_mono
  intro p
  refine (uProb_mono ?_).trans (oracle_three a b c (readPerm p u x)
    ((readPerm p z).symm y) (readPerm p v) (readPerm p w) hd)
  intro q he
  apply (readPerm p z).eq_symm_apply.mpr
  simpa only [readPerm_append, readPerm, readPerm_update _ _ _ _ hu,
    readPerm_update _ _ _ _ hv, readPerm_update _ _ _ _ hw, readPerm_update _ _ _ _ hz,
    Equiv.trans_apply, Function.update_self] using he

theorem word_pair (x y : A) (i : ι) (a b : Bool) (u v w : List (Signed ι))
    (hu : Avoid i u) (hv : Avoid i v) (hw : Avoid i w)
    (hd : 2 < Fintype.card A)
    (hfix : ∀ t : A, uProb (fun p : ι → Equiv.Perm A => readPerm p v t = t)
      ≤ 1 / (Fintype.card A : ℝ)) :
    uProb (fun p : ι → Equiv.Perm A =>
      readPerm p (u ++ (i,a) :: (v ++ (i,b) :: w)) x = y)
      ≤ 10 / ((Fintype.card A : ℝ) - 2) := by
  have ht : (2 : ℝ) < Fintype.card A := by exact_mod_cast hd
  let δ := 1 / ((Fintype.card A : ℝ) - 2)
  let fix := fun (p : ι → Equiv.Perm A) (t : A) => readPerm p v t = t
  have hoff : uMean (fun p => uProb (fix p)) ≤ 1 / (Fintype.card A : ℝ) := by
    have : Nonempty A := ⟨x⟩
    simp_rw [uProb_eq_uMean]
    rw [uMean_comm, ← uMean_const (Ω := A) (1 / (Fintype.card A : ℝ))]
    exact uMean_mono hfix
  rw [uProb_resample i]
  refine le_trans (b := uMean (fun p => 2 * δ + uProb (fix p))) ?_ ?_
  · apply uMean_mono
    intro p
    refine le_trans ?_ (add_le_add (le_refl (2 * δ))
      (uProb_oracle_expectation a (readPerm p u x) (fix p)))
    refine (uProb_mono ?_).trans (oracle_pair a b (readPerm p u x)
      ((readPerm p w).symm y) (readPerm p v) hd)
    intro q he
    apply (readPerm p w).eq_symm_apply.mpr
    simpa only [readPerm_append, readPerm, readPerm_update _ _ _ _ hu,
      readPerm_update _ _ _ _ hv, readPerm_update _ _ _ _ hw,
      Equiv.trans_apply, Function.update_self] using he
  · have add : uMean (fun p => 2 * δ + uProb (fix p)) =
          2 * δ + uMean (fun p => uProb (fix p)) := by
      have e := uMean_const (Ω := ι → Equiv.Perm A) (2*δ)
      unfold uMean at *
      rw [Finset.sum_add_distrib, add_div, e]
    rw [add]
    have hδ : 1 / (Fintype.card A : ℝ) ≤ δ :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hn : 0 ≤ δ := le_trans (by positivity) hδ
    rw [show 10 / ((Fintype.card A : ℝ) - 2) = 10 * δ by unfold δ; rw [← mul_div_assoc, mul_one]]
    linarith

theorem oracle_square (a : Bool) (x y : A) (hd : 2 < Fintype.card A) :
    uProb (fun p : Equiv.Perm A => oracle a p (oracle a p x) = y)
      ≤ 10 / ((Fintype.card A : ℝ) - 2) := by
  cases a
  case' true =>
    rw [← uProb_equiv (Equiv.inv (Equiv.Perm A))]
    change uProb (fun p : Equiv.Perm A => p (p x) = y) ≤ _
  all_goals
    let F := fun p : Equiv.Perm A => p x ∉ ({x} : Finset A) ∧ p (p x) = y
    let E := fun p : Equiv.Perm A => p x = x
    have hf : uProb F ≤ 1 / ((Fintype.card A : ℝ) - 2) := by
      refine perm_fresh (fun _ => {x}) (fun p => p x) (fun _ => y) 2 hd (by simp) ?_
      exact fun p q h => ⟨h _ (by simp),rfl⟩
    have he : uProb E ≤ 1 / ((Fintype.card A : ℝ) - 2) := perm_query x x hd
    refine (uProb_mono (Q := fun p => F p ∨ E p) ?_).trans ((uProb_union_le F E).trans ?_)
    · intro p hp
      by_cases h : p x = x
      · exact Or.inr h
      · exact Or.inl ⟨by simpa using h, hp⟩
    · have ht : (2 : ℝ) < Fintype.card A := by exact_mod_cast hd
      have hh : 0 ≤ 1 / ((Fintype.card A : ℝ) - 2) := by positivity
      rw [show 10 / ((Fintype.card A : ℝ) - 2) = 10 * (1 / ((Fintype.card A : ℝ) - 2)) by
        rw [← mul_div_assoc, mul_one]]
      linarith

theorem word_square (x y : A) (i : ι) (a : Bool) (u v : List (Signed ι))
    (hu : Avoid i u) (hv : Avoid i v) (hd : 2 < Fintype.card A) :
    uProb (fun p : ι → Equiv.Perm A => readPerm p (u ++ (i,a) :: (i,a) :: v) x = y)
      ≤ 10 / ((Fintype.card A : ℝ) - 2) := by
  rw [uProb_resample i, ← uMean_const (Ω := ι → Equiv.Perm A) (10 / ((Fintype.card A : ℝ) - 2))]
  apply uMean_mono
  intro p
  refine (uProb_mono ?_).trans (oracle_square a (readPerm p u x) ((readPerm p v).symm y) hd)
  intro q he
  apply (readPerm p v).eq_symm_apply.mpr
  simpa only [readPerm_append, readPerm, readPerm_update _ _ _ _ hu,
    readPerm_update _ _ _ _ hv, Equiv.trans_apply, Function.update_self] using he

end Uniform

def Red (w : List (Signed ι)) : Prop :=
  w.IsChain fun a b => a.1 = b.1 → a.2 = b.2

def freq [DecidableEq ι] (i : ι) (w : List (Signed ι)) : ℕ := (w.map Prod.fst).count i

section Split
variable [DecidableEq ι]

@[simp] theorem freq_append (i : ι) (u v : List (Signed ι)) :
    freq i (u ++ v) = freq i u + freq i v := by simp [freq]

@[simp] theorem freq_cons (i j : ι) (b : Bool) (w : List (Signed ι)) :
    freq i ((j,b) :: w) = freq i w + if j = i then 1 else 0 := by
  simp [freq,List.count_cons]

theorem freq_zero (i : ι) (w : List (Signed ι)) : freq i w = 0 ↔ Avoid i w :=
  List.count_eq_zero

theorem peel {i : ι} {w : List (Signed ι)} {k : ℕ} (h : freq i w = k+1) :
    ∃ u b v, w = u ++ (i,b) :: v ∧ Avoid i u ∧ freq i v = k := by
  induction w with
  | nil => simp [freq] at h
  | cons a w ih =>
    rcases a with ⟨j,b⟩
    rw [freq_cons] at h
    by_cases hj : j=i
    · subst j
      exact ⟨[],b,w,rfl,by simp [Avoid],by simpa using h⟩
    · obtain ⟨u,c,v,e,hu,hv⟩ := ih (by simpa [hj] using h)
      refine ⟨(j,b)::u,c,v,by rw [e]; rfl,?_,hv⟩
      simpa [Avoid,Ne.symm hj] using hu

def PairAt (w : List (Signed ι)) (k : ℕ) : Prop :=
  ∃ (i : ι) (a b : Bool) (u v z : List (Signed ι)),
    w = u ++ (i,a) :: (v ++ (i,b) :: z) ∧ v.length = k

theorem has_pair {w : List (Signed ι)} {i : ι} (h : 2 ≤ freq i w) :
    ∃ k, PairAt w k := by
  obtain ⟨u,a,r,e,_,hr⟩ := peel (i := i) (w := w) (k := freq i w - 1) (by omega)
  obtain ⟨v,b,z,f,_,_⟩ := peel (i := i) (w := r) (k := freq i r - 1) (by omega)
  exact ⟨v.length,i,a,b,u,v,z,by rw [e,f],rfl⟩

omit [DecidableEq ι] in
theorem shorter_pair {u v z : List (Signed ι)} {i : ι} {a b : Bool} {k : ℕ}
    (h : PairAt v k) :
    PairAt (u ++ (i,a) :: (v ++ (i,b) :: z)) k ∧ k < v.length := by
  obtain ⟨j,c,e,U,V,Z,hv,hk⟩ := h
  subst v
  constructor
  · exact ⟨j,c,e,u ++ (i,a)::U,V,Z ++ (i,b)::z,by simp,hk⟩
  · simp
    omega
end Split

/-- The actual one-level estimate for independent permutations: singleton,
odd triple, or the closest doubled pair of underlying symbols. -/
theorem one_level [DecidableEq ι] [Fintype ι] [DecidableEq A] [Fintype A]
    (x y : A) (w : List (Signed ι)) (hne : w ≠ []) (hr : Red w)
    (hsmall : ∀ i, freq i w ≤ 3) (hd : 2 < Fintype.card A) :
    uProb (fun p : ι → Equiv.Perm A => readPerm p w x = y) ≤ 10 / ((Fintype.card A : ℝ) - 2) := by
  by_cases single : ∃ i, freq i w = 1
  · obtain ⟨i, hi⟩ := single
    obtain ⟨u,a,v,h,hu,hv⟩ := peel (k := 0) hi
    subst w
    refine (word_single x y i a u v hu ((freq_zero _ _).mp hv)).trans ?_
    have ht : (2 : ℝ) < Fintype.card A := by exact_mod_cast hd
    exact (one_div_le_one_div_of_le (by linarith : 0 < (Fintype.card A : ℝ) - 2) (by linarith)).trans
      (div_le_div_of_nonneg_right (by norm_num) (by linarith))
  by_cases triple : ∃ i, freq i w = 3
  · obtain ⟨i, hi⟩ := triple
    obtain ⟨u,a,v,h,hu,hv⟩ := peel (k := 2) hi
    obtain ⟨r,b,t,e,hr',ht⟩ := peel (k := 1) hv
    obtain ⟨s,c,z,f,hs,hz⟩ := peel (k := 0) ht
    rw [h,e,f]
    exact word_triple x y i a b c u r s z hu hr' hs ((freq_zero _ _).mp hz) hd
  have two : ∀ i, freq i w ≤ 2 := by
    intro i
    have h₁ := hsmall i
    have h₂ : freq i w ≠ 3 := fun he => triple ⟨i,he⟩
    omega
  have hp : ∃ k, PairAt w k := by
    cases w with
    | nil => contradiction
    | cons c w =>
      obtain ⟨i,a⟩ := c
      have hi : freq i ((i,a)::w) ≠ 1 := fun he => single ⟨i,he⟩
      exact has_pair (i := i) (by simp at hi ⊢; omega)
  obtain ⟨i,a,b,u,v,z,he,hv⟩ := Nat.find_spec hp
  subst w
  have hf := two i
  simp only [freq_append, freq_cons, ↓reduceIte] at hf
  have hu : Avoid i u := (freq_zero _ _).mp (by omega)
  have hv' : Avoid i v := (freq_zero _ _).mp (by omega)
  have hz : Avoid i z := (freq_zero _ _).mp (by omega)
  cases v with
  | nil =>
    have hab : a = b := by
      have hh := (List.isChain_append.mp hr).2.1
      exact (List.isChain_cons_cons.mp hh).1 rfl
    subst b
    exact word_square x y i a u z hu hz hd
  | cons c v =>
    obtain ⟨j,d⟩ := c
    have hj : Avoid j v := by
      by_contra h
      have hj' : 0 < freq j v := Nat.pos_of_ne_zero (mt (freq_zero _ _).mp h)
      obtain ⟨k,hk⟩ := has_pair (i := j) (w := (j,d)::v) (by simp; omega)
      obtain ⟨hp',hk'⟩ := shorter_pair (u := u) (z := z) (i := i) (a := a) (b := b) hk
      have hmin := Nat.find_min' hp hp'
      omega
    exact word_pair x y i a b u ((j,d)::v) z hu hv' hz hd (fun t =>
      word_single t t j d [] v (by simp [Avoid]) hj)



section Lift
variable {B : Type*}

/-- One step of the independent tower. The extra coordinate is acted on by
the local permutation at the input vertex of the positive edge. -/
def towerLift (p : ι → Equiv.Perm A) (q : ι × A → Equiv.Perm B) (i : ι) :
    Equiv.Perm (A × B) where
  toFun z := (p i z.1, q (i,z.1) z.2)
  invFun z := ((p i).symm z.1, (q (i,(p i).symm z.1)).symm z.2)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

def atVertex (p : ι → Equiv.Perm A) (x : A) (s : Signed ι) : Signed (ι × A) :=
  ((s.1,source s.2 (p s.1) x),s.2)

def traceWord (p : ι → Equiv.Perm A) (x : A) :
    List (Signed ι) → List (Signed (ι × A))
  | [] => []
  | (i,b) :: w => atVertex p x (i,b) :: traceWord p (oracle b (p i) x) w

theorem trace_read (p : ι → Equiv.Perm A) (q : ι × A → Equiv.Perm B)
    (w : List (Signed ι)) (x : A) (y : B) :
    readPerm (towerLift p q) w (x,y) = (readPerm p w x, readPerm q (traceWord p x w) y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    cases b
    · exact ih (p i x) (q (i,x) y)
    · exact ih ((p i).symm x) ((q (i,(p i).symm x)).symm y)

theorem trace_append (p : ι → Equiv.Perm A) (x : A) (u v : List (Signed ι)) :
    traceWord p x (u ++ v) = traceWord p x u ++ traceWord p (readPerm p u x) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i,b⟩ := a
    simp only [List.cons_append, traceWord, readPerm, Equiv.trans_apply, ih]

@[simp] theorem trace_length (p : ι → Equiv.Perm A) (x : A) (w : List (Signed ι)) :
    (traceWord p x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    simp [traceWord, ih]

theorem trace_red (p : ι → Equiv.Perm A) (x : A) (w : List (Signed ι)) (h : Red w) :
    Red (traceWord p x w) := by
  induction w generalizing x with
  | nil => exact List.IsChain.nil
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    cases w with
    | nil => simp [Red, traceWord]
    | cons a w =>
      obtain ⟨j,c⟩ := a
      obtain ⟨h₁,h₂⟩ := List.isChain_cons_cons.mp h
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => h₁ (congrArg (fun t : ι × A => t.1) e), ih _ h₂⟩

theorem trace_split (p : ι → Equiv.Perm A) (x : A) (w : List (Signed ι))
    (l : List (Signed (ι × A))) (a : Signed (ι × A)) (r : List (Signed (ι × A)))
    (h : traceWord p x w = l ++ a :: r) :
    ∃ u s v, w = u ++ s :: v ∧ u.length = l.length ∧
      a = atVertex p (readPerm p u x) s ∧
      traceWord p (readPerm p (u ++ [s]) x) v = r := by
  induction l generalizing w x with
  | nil =>
    cases w with
    | nil => simp [traceWord] at h
    | cons b w =>
      obtain ⟨i,b⟩ := b
      simp only [traceWord, List.nil_append, List.cons.injEq] at h
      exact ⟨[],(i,b),w,rfl,rfl,h.1.symm,h.2⟩
  | cons b l ih =>
    cases w with
    | nil => simp [traceWord] at h
    | cons c w =>
      obtain ⟨i,c⟩ := c
      simp only [traceWord, List.cons_append, List.cons.injEq] at h
      obtain ⟨u,s,v,e,hu,ha,hr⟩ := ih _ _ h.2
      exact ⟨(i,c)::u,s,v, by rw [e]; rfl,by simp [hu],ha,hr⟩
end Lift


/-- Four occurrences force a short gap between two consecutive occurrences. -/
theorem four_short [DecidableEq ι] {i : ι} {w : List (Signed ι)} (h : 4 ≤ freq i w) :
    ∃ k, PairAt w k ∧ 2*(k+2) ≤ w.length := by
  obtain ⟨u,a,w₁,e₁,_,h₁⟩ := peel (w := w) (i := i) (k := freq i w - 1) (by omega)
  obtain ⟨v,b,w₂,e₂,_,h₂⟩ := peel (w := w₁) (i := i) (k := freq i w₁ - 1) (by omega)
  obtain ⟨r,c,w₃,e₃,_,h₃⟩ := peel (w := w₂) (i := i) (k := freq i w₂ - 1) (by omega)
  obtain ⟨s,d,z,e₄,_,_⟩ := peel (w := w₃) (i := i) (k := freq i w₃ - 1) (by omega)
  have hw : w.length = u.length + (v.length + (r.length + (s.length + (z.length+1) + 1) + 1) + 1) := by
    rw [e₁,e₂,e₃,e₄]
    simp only [List.length_append, List.length_cons]
  by_cases hv : 2*(v.length+2) ≤ w.length
  · exact ⟨v.length,⟨i,a,b,u,v,w₂,by rw [e₁,e₂],rfl⟩,hv⟩
  by_cases hr : 2*(r.length+2) ≤ w.length
  · exact ⟨r.length,⟨i,b,c,u ++ (i,a)::v,r,w₃,by rw [e₁,e₂,e₃]; simp,rfl⟩,hr⟩
  exact ⟨s.length,⟨i,c,d,u ++ (i,a)::(v ++ (i,b)::r),s,z,
    by rw [e₁,e₂,e₃,e₄]; simp,rfl⟩,by omega⟩

/-- The equal positive-edge inputs in a short gap form a nonempty fixed
subword. The endpoint convention uses the output for a negative occurrence. -/
theorem gap_subword (p : ι → Equiv.Perm A) (x : A) (w : List (Signed ι))
    (hr : Red w) {k : ℕ} (hp : PairAt (traceWord p x w) k) :
    ∃ u v z, w = u ++ (v ++ z) ∧ v ≠ [] ∧ v.length ≤ k+2 ∧
      readPerm p v (readPerm p u x) = readPerm p u x := by
  obtain ⟨i,b,c,l,m,r,h,hm⟩ := hp
  obtain ⟨u,⟨j,e⟩,w₁,eq₁,_,h₁,ht⟩ := trace_split p x w l _ _ h
  obtain ⟨v,⟨j',e'⟩,z,eq₂,hv,h₂,_⟩ := trace_split p _ w₁ m _ _ ht
  rw [eq₁,eq₂] at hr ⊢
  have ha := congrArg Prod.fst h₁
  have hb := congrArg Prod.fst h₂
  have he := ha.symm.trans hb
  have hj : j = j' := congrArg (fun t : ι × A => t.1) he
  subst j'
  have he' := congrArg (fun t : ι × A => t.2) he
  change source e (p j) (readPerm p u x) =
    source e' (p j) (readPerm p v (readPerm p (u ++ [(j,e)]) x)) at he'
  cases e <;> cases e'
  · refine ⟨u,(j,false)::v,(j,false)::z,by simp,by simp,by simp; omega,?_⟩
    simpa [source,readPerm] using he'.symm
  · refine ⟨u,(j,false)::(v ++ [(j,true)]),z,by simp,by simp,by simp; omega,?_⟩
    simpa [source,readPerm] using he'.symm
  · have hn : v ≠ [] := by
      intro hz
      subst v
      have hh := (List.isChain_append.mp hr).2.1
      have hf : true = false := (List.isChain_cons_cons.mp hh).1 rfl
      contradiction
    exact ⟨u ++ [(j,true)],v,(j,false)::z,by simp,hn,by omega,by simpa [source,readPerm] using he'.symm⟩
  · refine ⟨u ++ [(j,true)],v ++ [(j,true)],z,by simp,by simp,by simp; omega,?_⟩
    simpa [source,readPerm] using he'.symm

def crowded [DecidableEq ι] [DecidableEq A] (p : ι → Equiv.Perm A) (x : A)
    (w : List (Signed ι)) : Prop := ∃ i, 4 ≤ freq i (traceWord p x w)

theorem crowded_pair [DecidableEq ι] [DecidableEq A] (p : ι → Equiv.Perm A)
    (x : A) (w : List (Signed ι)) (hr : Red w) (h : crowded p x w) :
    ∃ i ∈ range w.length, ∃ j ∈ range w.length,
      let v := (w.drop i).take (j+1)
      v ≠ [] ∧ v.length ≤ w.length / 2 ∧
        readPerm p v (readPerm p (w.take i) x) = readPerm p (w.take i) x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨k,hk,hs⟩ := four_short ha
  rw [trace_length] at hs
  obtain ⟨u,v,z,hw,hv,hle,he⟩ := gap_subword p x w hr hk
  have hw' : w.length = u.length + (v.length + z.length) := by
    rw [hw]; simp only [List.length_append]
  have hn := List.length_pos_of_ne_nil hv
  refine ⟨u.length,mem_range.mpr (by omega),v.length-1,mem_range.mpr (by omega),?_⟩
  have h' : v.length - 1 + 1 = v.length := by omega
  simp only [hw,h',List.take_left,List.drop_left,List.length_append]
  exact ⟨hv,by omega,he⟩


section Covariance
variable {Ω B : Type*}

/-- Point transitivity by simultaneous conjugation of all random generators. -/
def Homogeneous (p : Ω → ι → Equiv.Perm A) : Prop :=
  ∀ x y : A, ∃ e : Equiv.Perm A, ∃ f : Equiv.Perm Ω, e x = y ∧
    ∀ ω i z, p (f ω) i (e z) = e (p ω i z)

def nextLaw (p : Ω → ι → Equiv.Perm A) :
    Ω × (ι × A → Equiv.Perm B) → ι → Equiv.Perm (A × B) :=
  fun z => towerLift (p z.1) z.2

def relabelPerm (e : Equiv.Perm A) : Equiv.Perm (Equiv.Perm A) where
  toFun r := e.symm.trans (r.trans e)
  invFun r := e.trans (r.trans e.symm)
  left_inv := by intro r; ext a; simp
  right_inv := by intro r; ext a; simp

theorem homogeneous_next [DecidableEq B] {p : Ω → ι → Equiv.Perm A}
    (hh : Homogeneous p) : Homogeneous (nextLaw (B := B) p) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩
  obtain ⟨e,f,hx,he⟩ := hh x x'
  let g := Equiv.swap y y'
  let h : Equiv.Perm (ι × A → Equiv.Perm B) :=
    Equiv.arrowCongr (Equiv.prodCongr (Equiv.refl ι) e) (relabelPerm g)
  refine ⟨Equiv.prodCongr e g, Equiv.prodCongr f h, by simp [hx,g], ?_⟩
  rintro ⟨ω,q⟩ i ⟨a,b⟩
  change (p (f ω) i (e a), h q (i,e a) (g b)) = (e (p ω i a), g (q (i,a) b))
  rw [he]
  congr 1
  change g (q (i,e.symm (e a)) (g.symm (g b))) = _
  simp

theorem readPerm_conj {p p' : ι → Equiv.Perm A} {e : Equiv.Perm A}
    (he : ∀ i x, p' i (e x) = e (p i x)) (w : List (Signed ι)) (x : A) :
    readPerm p' w (e x) = e (readPerm p w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have hor : oracle b (p' i) (e x) = e (oracle b (p i) x) := by
      cases b
      · exact he i x
      · apply (p' i).injective
        simp [he]
    simp only [readPerm, Equiv.trans_apply, hor, ih]

/-- The endpoint after the prefix can be random and correlated with the
following word. Transitivity and averaging remove this dependence. -/
theorem echo_average [Fintype Ω] [Fintype A] (p : Ω → ι → Equiv.Perm A)
    (hh : Homogeneous p) (u v : List (Signed ι)) (x : A) :
    uProb (fun ω => readPerm (p ω) v (readPerm (p ω) u x) = readPerm (p ω) u x) =
      uMean (fun y : A => uProb (fun ω => readPerm (p ω) v y = y)) := by
  let E := fun y ω => readPerm (p ω) v (readPerm (p ω) u y) = readPerm (p ω) u y
  let D := fun ω y => readPerm (p ω) v y = y
  have h : ∀ y, uProb (E y) = uProb (E x) := by
    intro y
    obtain ⟨e,f,hx,he⟩ := hh x y
    rw [← uProb_equiv f, ← hx]
    congr 1
    funext ω
    simp only [E, readPerm_conj (he ω), Equiv.apply_eq_iff_eq]
  have : Nonempty A := ⟨x⟩
  calc
    _ = uMean (fun y => uProb (E y)) := by simp [h,E]
    _ = uMean (fun ω => uProb (fun y => E y ω)) := by
      simp only [uProb_eq_uMean]
      exact uMean_comm _
    _ = uMean (fun ω => uProb (D ω)) := by
      congr 1
      funext ω
      exact uProb_equiv (readPerm (p ω) u) (D ω)
    _ = _ := by
      simp only [uProb_eq_uMean]
      exact uMean_comm _
end Covariance

/-- Recursion for the independent tower coefficient. -/
def towerCoeff (θ : ℝ) (n : ℕ) : ℝ :=
  if h : n = 0 then 1 else
    1 + (n : ℝ)^2 * towerCoeff θ (n / 2) / θ
termination_by n
decreasing_by omega

theorem towerCoeff_ge_one {θ : ℝ} (ht : 0 < θ) (n : ℕ) :
    1 ≤ towerCoeff θ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [towerCoeff]
    split
    · exact le_rfl
    · have hh := ih (n / 2) (by omega)
      have hg : 0 ≤ towerCoeff θ (n / 2) := by linarith
      exact le_add_of_nonneg_right (by positivity)

theorem towerCoeff_step {θ : ℝ} (ht : 0 < θ) (n : ℕ) :
    θ * towerCoeff θ n + (n : ℝ)^2 * towerCoeff θ (n / 2) ≤ (2 * θ) * towerCoeff θ n := by
  rw [towerCoeff]
  split
  · rename_i h
    subst n
    simp
    linarith
  · field_simp
    linarith

section Est
variable {Ω B : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω]
    [DecidableEq A] [Fintype A]
    [DecidableEq B] [Fintype B]

/-- Quantitative invariant under independent wreath extensions. -/
structure TowerEstimate (p : Ω → ι → Equiv.Perm A) (height : ℕ) (θ : ℝ) : Prop where
  symmetry : Homogeneous p
  endpoint : ∀ (n : ℕ) (w : List (Signed ι)) (x y : A),
    Red w → w ≠ [] → w.length ≤ n →
    uProb (fun ω => readPerm (p ω) w x = y) ≤ towerCoeff θ n * (2 * θ)^height

omit [DecidableEq ι] [Fintype ι] in
theorem tower_base {θ : ℝ} (ht : 0 < θ) :
    TowerEstimate (fun (_ : Unit) (_ : ι) => Equiv.refl Unit) 0 θ where
  symmetry := by
    intro x y
    exact ⟨Equiv.refl _,Equiv.refl _,Subsingleton.elim _ _,fun _ _ _ => rfl⟩
  endpoint := by
    intro n w x y _ _ _
    rw [pow_zero, mul_one]
    exact (uProb_le_one _).trans (towerCoeff_ge_one ht n)

omit [Fintype ι] in
theorem tower_crowd {p : Ω → ι → Equiv.Perm A} {height : ℕ} {θ : ℝ}
    (ht : 0 < θ) (he : TowerEstimate p height θ)
    (n : ℕ) (w : List (Signed ι)) (x : A)
    (hr : Red w) (hl : w.length ≤ n) :
    uProb (fun ω => crowded (p ω) x w) ≤
      (n : ℝ)^2 * (towerCoeff θ (n/2) * (2*θ)^height) := by
  have : Nonempty A := ⟨x⟩
  let ev := fun (z : ℕ × ℕ) (ω : Ω) =>
    let v := (w.drop z.1).take (z.2+1)
    v ≠ [] ∧ v.length ≤ n/2 ∧
      readPerm (p ω) v (readPerm (p ω) (w.take z.1) x) = readPerm (p ω) (w.take z.1) x
  have hub : ∀ z, uProb (ev z) ≤ towerCoeff θ (n/2) * (2*θ)^height := by
    rintro ⟨i,j⟩
    let v := (w.drop i).take (j+1)
    have hv : Red v := (List.IsChain.drop hr i).take (j+1)
    by_cases ok : v ≠ [] ∧ v.length ≤ n/2
    · refine le_trans (uProb_mono (Q := fun ω =>
        readPerm (p ω) v (readPerm (p ω) (w.take i) x) = readPerm (p ω) (w.take i) x)
        (fun _ h => h.2.2)) ?_
      rw [echo_average p he.symmetry, ← uMean_const (Ω := A)
        (towerCoeff θ (n/2) * (2*θ)^height)]
      exact uMean_mono (fun t => he.endpoint _ v t t hv ok.1 ok.2)
    · have hh : ev (i,j) = fun _ => False := by
        funext ω
        exact propext ⟨fun h => ok ⟨h.1,h.2.1⟩, fun h => h.elim⟩
      have hn : 0 ≤ towerCoeff θ (n/2) := le_trans zero_le_one (towerCoeff_ge_one ht _)
      rw [hh]
      simp only [uProb,↓reduceIte,Finset.sum_const_zero,zero_div]
      positivity
  refine (uProb_mono ?_).trans ((uProb_biUnion_le (range n ×ˢ range n) ev).trans ?_)
  · intro ω hω
    obtain ⟨i,hi,j,hj,hv,hlen,hfix⟩ := crowded_pair (p ω) x w hr hω
    refine ⟨(i,j),mem_product.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le hl),
      mem_range.mpr ((mem_range.mp hj).trans_le hl)⟩,hv,?_,hfix⟩
    exact hlen.trans (Nat.div_le_div_right hl)
  · refine (Finset.sum_le_sum (fun z _ => hub z)).trans ?_
    simp [sq]

/-- Condition on the previous levels. If the trajectory at the preceding
level was not crowded, the fresh child label test is at most θ. -/
theorem tower_step_prob {p : Ω → ι → Equiv.Perm A} {θ : ℝ}
    (hd : 2 < Fintype.card B) (hb : 10 / ((Fintype.card B : ℝ) - 2) ≤ θ) (ht : 0 < θ)
    (w : List (Signed ι)) (x y : A × B) (hr : Red w) (hn : w ≠ []) :
    uProb (fun z => readPerm (nextLaw p z) w x = y) ≤
      θ * uProb (fun ω => readPerm (p ω) w x.1 = y.1) + uProb (fun ω => crowded (p ω) x.1 w) := by
  let E := fun ω => readPerm (p ω) w x.1 = y.1
  let C := fun ω => crowded (p ω) x.1 w
  let D := fun ω => E ω ∧ ¬ C ω
  let P := fun (ω : Ω) (q : ι × A → Equiv.Perm B) => readPerm q (traceWord (p ω) x.1 w) x.2 = y.2
  have hub : uProb (fun z : Ω × (ι × A → Equiv.Perm B) => D z.1 ∧ P z.1 z.2) ≤ uProb D * θ := by
    apply uProb_gate_le
    intro ω hω
    refine (one_level _ _ _ ?_ (trace_red (p ω) x.1 w hr) ?_ hd).trans hb
    · intro e
      have he := congrArg List.length e
      simp [hn] at he
    · intro i
      exact Nat.le_of_not_lt (fun hi => hω.2 ⟨i,hi⟩)
  refine (uProb_mono (Q := fun z : Ω × (ι × A → Equiv.Perm B) =>
      (D z.1 ∧ P z.1 z.2) ∨ C z.1) ?_).trans ((uProb_union_le _ _).trans ?_)
  · rintro ⟨ω,q⟩ h
    by_cases hc : C ω
    · exact Or.inr hc
    · change readPerm (towerLift (p ω) q) w (x.1,x.2) = y at h
      rw [trace_read] at h
      exact Or.inl ⟨⟨congrArg Prod.fst h,hc⟩,congrArg Prod.snd h⟩
  · rw [uProb_first, mul_comm θ]
    exact add_le_add (hub.trans (mul_le_mul_of_nonneg_right
      (uProb_mono fun _ h => h.1) ht.le)) le_rfl

theorem TowerEstimate.extend {p : Ω → ι → Equiv.Perm A} {height : ℕ} {θ : ℝ}
    (he : TowerEstimate p height θ) (ht : 0 < θ)
    (hd : 2 < Fintype.card B) (hb : 10 / ((Fintype.card B : ℝ) - 2) ≤ θ) :
    TowerEstimate (nextLaw (B := B) p) (height+1) θ where
  symmetry := homogeneous_next he.symmetry
  endpoint := by
    intro n w x y hr hn hl
    refine (tower_step_prob (p := p) hd hb ht w x y hr hn).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (he.endpoint n w x.1 y.1 hr hn hl) ht.le)
      (tower_crowd ht he n w x.1 hr hl)).trans ?_
    have hs := mul_le_mul_of_nonneg_right (towerCoeff_step ht n) (pow_nonneg (by positivity : 0 ≤ 2*θ) height)
    rw [pow_succ (2*θ) height]
    linarith only [hs]

end Est

section ActualTower
variable {Ω Ω' B : Type*}

theorem TowerEstimate.relabel [Fintype Ω] [Fintype Ω'] {p : Ω → ι → Equiv.Perm A}
    {height : ℕ} {θ : ℝ} (he : TowerEstimate p height θ)
    (a : A ≃ B) (b : Ω ≃ Ω') :
    TowerEstimate (fun ω' i => a.permCongr (p (b.symm ω') i)) height θ where
  symmetry := by
    intro x y
    obtain ⟨e,f,he',hf⟩ := he.symmetry (a.symm x) (a.symm y)
    refine ⟨a.permCongr e, b.permCongr f, by simp [he'], ?_⟩
    intro ω i z
    simp [hf]
  endpoint := by
    intro n w x y hr hn hl
    rw [← uProb_equiv b]
    refine (uProb_mono ?_).trans (he.endpoint n w (a.symm x) (a.symm y) hr hn hl)
    intro ω h
    simp only [Equiv.symm_apply_apply] at h
    have hp : readPerm (fun i => a.permCongr (p ω i)) w x =
        a (readPerm (p ω) w (a.symm x)) := by
      clear h hr hn hl
      induction w generalizing x with
      | nil => simp [readPerm]
      | cons c w ih =>
        obtain ⟨i,r⟩ := c
        simp only [readPerm, Equiv.trans_apply]
        rw [ih]
        have hs : (a.permCongr (p ω i)).symm = a.permCongr (p ω i).symm := rfl
        cases r <;> simp [oracle,hs]
    rw [hp] at h
    exact a.eq_symm_apply.mpr h

/-- A separate fresh uniform permutation for every symbol and input prefix. -/
abbrev TowerSample (ι : Type*) (w : ℕ → ℕ) (k : ℕ) :=
  (t : Fin k) → ι × Ray w t.val → Equiv.Perm (Fin (w t.val))

def towerRaySnoc (w : ℕ → ℕ) (k : ℕ) : Ray w k × Fin (w k) ≃ Ray w (k+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun i : Fin (k+1) => Fin (w i.val)))

def towerSampleSnoc (ι : Type*) (w : ℕ → ℕ) (k : ℕ) :
    TowerSample ι w k × (ι × Ray w k → Equiv.Perm (Fin (w k))) ≃ TowerSample ι w (k+1) :=
  (Equiv.prodComm _ _).trans
    (Fin.snocEquiv (fun i : Fin (k+1) => ι × Ray w i.val → Equiv.Perm (Fin (w i.val))))

def independentAction (ι : Type*) (w : ℕ → ℕ) :
    (k : ℕ) → TowerSample ι w k → ι → Equiv.Perm (Ray w k)
  | 0, _, _ => Equiv.refl _
  | k+1, ω, i => (towerRaySnoc w k).permCongr
      (nextLaw (independentAction ι w k) ((towerSampleSnoc ι w k).symm ω) i)

theorem independent_estimate [Fintype ι] [DecidableEq ι] (w : ℕ → ℕ) (k : ℕ)
    {θ : ℝ} (ht : 0 < θ) (hw : ∀ i < k, 2 < w i)
    (hb : ∀ i < k, 10 / ((w i : ℝ) - 2) ≤ θ) :
    TowerEstimate (independentAction ι w k) k θ := by
  induction k with
  | zero =>
    constructor
    · intro x y
      exact ⟨.refl _,.refl _,Subsingleton.elim _ _,fun _ _ _ => rfl⟩
    · intro n word x y hr hn hl
      rw [pow_zero, mul_one]
      exact (uProb_le_one _).trans (towerCoeff_ge_one ht n)
  | succ k ih =>
    have hold := ih (fun i hi => hw i (by omega)) (fun i hi => hb i (by omega))
    have hnew := hold.extend (B := Fin (w k)) ht
      (by simpa using hw k (by omega)) (by simpa using hb k (by omega))
    exact hnew.relabel (towerRaySnoc w k) (towerSampleSnoc ι w k)

/-- Explicit endpoint bound with no assumptions on the random action.
All coordinates are sampled from their full finite product. -/
theorem independent_endpoint [Fintype ι] [DecidableEq ι] (w : ℕ → ℕ) (k n : ℕ)
    {θ : ℝ} (ht : 0 < θ) (hw : ∀ i < k, 2 < w i)
    (hb : ∀ i < k, 10 / ((w i : ℝ) - 2) ≤ θ) (word : List (Signed ι))
    (hr : Red word) (hne : word ≠ []) (hl : word.length ≤ n) (x y : Ray w k) :
    uProb (fun ω => readPerm (independentAction ι w k ω) word x = y)
      ≤ towerCoeff θ n * (2*θ)^k :=
  (independent_estimate (ι := ι) w k ht hw hb).endpoint n word x y hr hne hl

theorem independent_return [Fintype ι] [DecidableEq ι] (w : ℕ → ℕ) (k n : ℕ)
    {θ : ℝ} (ht : 0 < θ) (hw : ∀ i < k, 2 < w i)
    (hb : ∀ i < k, 10 / ((w i : ℝ) - 2) ≤ θ) (word : List (Signed ι))
    (hr : Red word) (hne : word ≠ []) (hl : word.length ≤ n) :
    uProb (fun z : Ray w k × TowerSample ι w k =>
      readPerm (independentAction ι w k z.2) word z.1 = z.1)
      ≤ towerCoeff θ n * (2*θ)^k := by
  have : Nonempty (Ray w k) := ⟨fun i => ⟨0,(by have := hw i.val i.isLt; omega)⟩⟩
  rw [uProb_prod, ← uMean_const (Ω := Ray w k) (towerCoeff θ n * (2*θ)^k)]
  exact uMean_mono (fun x => independent_endpoint w k n ht hw hb word hr hne hl x x)
end ActualTower

end
end Caprace
