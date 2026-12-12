import Caprace.Probe

/-!
# Uniform regularity on bounded-depth forests

A test is recorded using only its transition signs. Different infinite sign
extensions give conjugate actions on the finite ray set. The estimates below
work simultaneously for all extensions.
-/

noncomputable section
open scoped Classical
open Finset

namespace Caprace.Probe
open Schreier

variable {n R k N L : ℕ} {σ τ : ℕ → Bool} {s t s' t' : Bool}

private theorem extend_eq (y : Letter n s) (z : Letter n s')
    (i : Fin (size n s t)) (j : Fin (size n s' t')) (ht : t = t')
    (hy : Sigma.mk (β := Letter n) s y = ⟨s',z⟩) (hi : i.val = j.val) :
    Sigma.mk (β := Letter n) t (extend t y i) = ⟨t', extend t' z j⟩ := by
  cases hy
  subst t'
  rw [Fin.ext hi]

private theorem branch_eq {a : ℕ}
    (hs : ∀ i ≤ a, σ i = τ i)
    (y : Letter n (σ 0)) (z : Letter n (τ 0))
    (hy : Sigma.mk (β := Letter n) (σ 0) y = ⟨τ 0,z⟩)
    (x : Ray (width n σ) a) (u : Ray (width n τ) a)
    (hx : ∀ i, (x i).val = (u i).val) :
    Sigma.mk (β := Letter n) (σ a) (branch σ y a x) = ⟨τ a,branch τ z a u⟩ := by
  induction a with
  | zero => exact hy
  | succ a ih =>
    rw [branch, branch]
    refine extend_eq _ _ _ _ (hs _ le_rfl) ?_ (hx (Fin.last a))
    exact ih (fun i hi => hs i (by omega)) _ _ (fun i => hx i.castSucc)

private theorem local_eq (D : Forest n R) (y : Letter n s) (z : Letter n s')
    (i : Fin (size n s t)) (j : Fin (size n s' t')) (ht : t = t')
    (hy : Sigma.mk (β := Letter n) s y = ⟨s',z⟩) (hi : i.val = j.val) :
    ((coord n s t (value D t y)).1 i).val =
      ((coord n s' t' (value D t' z)).1 j).val := by
  cases hy
  subst t'
  rw [Fin.ext hi]

def reindex (n : ℕ) (hs : ∀ i ≤ k, σ i = τ i) :
    Ray (width n σ) k ≃ Ray (width n τ) k :=
  let h (i : Fin k) : width n σ i.val = width n τ i.val := by
    rw [width, width, hs _ i.isLt.le, hs _ i.isLt]
  { toFun := fun x i => Fin.cast (h i) (x i)
    invFun := fun u i => Fin.cast (h i).symm (u i)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem reindex_action (D : Forest n R) (hs : ∀ i ≤ k, σ i = τ i)
    (y : Letter n (σ 0)) (z : Letter n (τ 0))
    (hy : Sigma.mk (β := Letter n) (σ 0) y = ⟨τ 0,z⟩)
    (x : Ray (width n σ) k) :
    reindex n hs (action σ D k y x) = action τ D k z (reindex n hs x) := by
  funext i
  apply Fin.ext
  change (action σ D k y x i).val = _
  rw [action_digit, action_digit]
  exact local_eq D _ _ _ _ (hs _ i.isLt)
    (branch_eq (fun j hj => hs j (le_trans hj i.isLt.le)) _ _ hy _ _ (fun _ => rfl)) rfl

theorem read_conj {A B I : Type*} (e : A ≃ B) (p : I → Equiv.Perm A) (q : I → Equiv.Perm B)
    (h : ∀ i x, e (p i x) = q i (e x)) (u : List (Signed I)) (x : A) :
    e (readPerm p u x) = readPerm q u (e x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i,b⟩ := a
    rw [readPerm, readPerm, Equiv.trans_apply, Equiv.trans_apply, ih]
    congr 1
    cases b
    · exact h _ _
    · apply (q i).eq_symm_apply.mpr
      rw [← h]
      simp [oracle]

/-- A default extension used only to index the finite list of tests. -/
def signs (s : Bool) (v : List Bool) : ℕ → Bool
  | 0 => s
  | i+1 => v[i]?.getD false

def tailSigns (σ : ℕ → Bool) (k : ℕ) := List.ofFn (fun i : Fin k => σ (i.val+1))

@[simp] theorem length_tailSigns (σ : ℕ → Bool) (k : ℕ) : (tailSigns σ k).length = k := by
  simp [tailSigns]

theorem signs_agree (σ : ℕ → Bool) (k : ℕ) :
    ∀ i ≤ k, σ i = signs (σ 0) (tailSigns σ k) i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    rw [signs, List.getElem?_eq_getElem (show i < (tailSigns σ k).length by
      rw [length_tailSigns]; omega)]
    simp [tailSigns]

theorem canon_fraction (D : Forest n R) (σ : ℕ → Bool) (k : ℕ)
    (u : List (Signed (Letter n (σ 0)))) :
    uProb (fun x => readPerm (action σ D k) u x = x) =
      uProb (fun x => readPerm (action (signs (σ 0) (tailSigns σ k)) D k) u x = x) := by
  let e := reindex n (signs_agree σ k)
  rw [← uProb_equiv e (fun x =>
    readPerm (action (signs (σ 0) (tailSigns σ k)) D k) u x = x)]
  congr 1
  funext x
  have hh := read_conj e (action σ D k) (action (signs (σ 0) (tailSigns σ k)) D k)
    (fun y z => reindex_action D (signs_agree σ k) y y rfl z) u x
  apply propext
  exact ⟨fun h => hh.symm.trans (congrArg e h),fun h => e.injective (hh.trans h)⟩

def bad (x : RegularTest n N) (D : Forest n R) : Prop :=
  Red x.word ∧ x.word ≠ [] ∧ (∀ z ∈ x.word, z.1.height + x.signs.length ≤ N+1) ∧
    (∀ z ∈ x.word, z.1.height + x.signs.length ≤ R+1) ∧
    Rates.R (n+1) N * Rates.β (n+1) ^ x.signs.length <
      uProb (fun y => readPerm (action (signs x.src x.signs) D x.signs.length) x.word y = y)

theorem regular_of_tests {D : Forest n R}
    (h : ¬ ∃ N ∈ Ico 1 (L+1), ∃ x : RegularTest n N, bad x D) : Regular D L := by
  intro N hN hL σ k hk u hu hne hl hd hr
  let x : RegularTest n N := ⟨σ 0,u,tailSigns σ k,hl,
    fun z hz => le_trans (Nat.le_add_right _ _) (hd z hz), by simpa using hk⟩
  rw [canon_fraction D σ]
  by_contra! hf
  apply h
  refine ⟨N, mem_Ico.mpr ⟨hN, Nat.lt_succ_of_le hL⟩, x, ?_⟩
  simp only [bad, x, length_tailSigns]
  refine ⟨hu,hne,hd,hr,?_⟩
  let f (l : ℕ) := uProb (fun x => readPerm (action (signs (σ 0) (tailSigns σ k)) D l) u x = x)
  exact hf.trans_eq (congrArg f (length_tailSigns σ k).symm)

theorem regular_prob_of_tests (hn : 401 ≤ n+1)
    (h : ∀ N ∈ Ico 1 (L+1), ∀ x : RegularTest n N,
      uProb (bad (R := R) x) ≤ (((n+1 : ℕ) : ℝ)⁻¹) ^ (64*N^2)) :
    (1:ℝ) / 2 ≤ uProb (fun D : Forest n R => Regular D L) := by
  have ht := RegularTest.stop_bound (by omega : 2 ≤ n+1) (fun _ => bad (R := R)) (L+1) h
  have hd : (2:ℝ) ≤ (↑(n+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n+1)
  have hhalf : (((n+1 : ℕ) : ℝ)⁻¹) ^ 10 ≤ 1 / 2 := by
    apply le_trans (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by linarith)) (show 1 ≤ 10 by decide))
    rw [pow_one, one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr hd
  let E := fun D : Forest n R => ∃ N ∈ Ico 1 (L+1), ∃ x : RegularTest n N, bad x D
  have hall : uProb (fun _ : Forest n R => True) ≤
      uProb (fun D : Forest n R => Regular D L) + uProb E := by
    refine le_trans ?_ (uProb_union_le _ _)
    exact uProb_mono fun _ _ => or_iff_not_imp_right.mpr regular_of_tests
  have ht1 : uProb (fun _ : Forest n R => True) = 1 := by simp [uProb_eq_uMean]
  rw [ht1] at hall
  have hb : uProb E ≤ 1 / 2 := ht.trans hhalf
  linarith

theorem regular_card_of_prob
    (hp : (1:ℝ) / 2 ≤ uProb (fun D : Forest n R => Regular D L)) :
    Fintype.card (Forest n R) ≤ 2 * (regular n R L).card := by
  rw [uProb_card, le_div_iff₀ (by positivity)] at hp
  unfold regular
  have he : (Fintype.card (Forest n R) : ℝ) ≤
      2 * ((univ.filter fun D : Forest n R => Regular D L).card : ℝ) := by linarith
  exact_mod_cast he


section Replay

variable {A B U I : Type*}

def splitLabel (pr : A → U) (v : Signed (I × A)) : Signed (I × U) :=
  ((v.1.1, pr v.1.2), v.2)

def splitRecord (pr : A → U) (tail : A → B) (v : Signed (I × A)) :
    Signed ((I × U) × B) := (((v.1.1, pr v.1.2), tail v.1.2), v.2)

/-- It suffices to match the permutations on the actually visited positive
edges, including for a word read with inverse orientations. -/
theorem edge_replay (b : Bool) (p : Equiv.Perm A) (q : Equiv.Perm B)
    (tail : A → B) (x : A)
    (h : q (tail (source b p x)) = tail (p (source b p x))) :
    oracle b q (tail x) = tail (oracle b p x) ∧
      source b q (tail x) = tail (source b p x) := by
  cases b
  · exact ⟨h,rfl⟩
  · have hq : q.symm (tail x) = tail (p.symm x) := by
      apply q.symm_apply_eq.mpr
      simpa [source] using h.symm
    exact ⟨hq,hq⟩

theorem trace_agree (p q : I → Equiv.Perm A) (x : A) (word : List (Signed I))
    (h : ∀ v ∈ traceWord p x word, q v.1.1 v.1.2 = p v.1.1 v.1.2) :
    readPerm q word x = readPerm p word x ∧ traceWord q x word = traceWord p x word := by
  induction word generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a word ih =>
    obtain ⟨i,b⟩ := a
    rw [traceWord] at h
    obtain ⟨he,hs⟩ := edge_replay b (p i) (q i) id x
      (h (atVertex p x (i,b)) (List.mem_cons_self ..))
    obtain ⟨hr,ht⟩ := ih (oracle b (p i) x) (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [id_eq] at he hs
    simp only [readPerm, Equiv.trans_apply, traceWord, atVertex, he, hs, ht, hr, and_self]

theorem trace_replay (p : I → Equiv.Perm A) (q : I × U → Equiv.Perm B)
    (pr : A → U) (tail : A → B) (x : A) (word : List (Signed I))
    (h : ∀ v ∈ traceWord p x word,
      q (v.1.1,pr v.1.2) (tail v.1.2) = tail (p v.1.1 v.1.2)) :
    readPerm q ((traceWord p x word).map (splitLabel pr)) (tail x) =
      tail (readPerm p word x) ∧
    traceWord q (tail x) ((traceWord p x word).map (splitLabel pr)) =
      (traceWord p x word).map (splitRecord pr tail) := by
  induction word generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a word ih =>
    obtain ⟨i,b⟩ := a
    rw [traceWord] at h
    obtain ⟨he,hs⟩ := edge_replay b (p i) (q (i,pr (source b (p i) x))) tail x
      (h (atVertex p x (i,b)) (List.mem_cons_self ..))
    obtain ⟨hr,ht⟩ := ih (oracle b (p i) x) (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [traceWord, atVertex, List.map_cons, splitLabel, splitRecord, readPerm,
      Equiv.trans_apply, he, hs, hr, ht, and_self]

/-- Projection of position labels preserves reduction because the original
alphabet symbol remains part of every projected label. -/
theorem trace_split_red (p : I → Equiv.Perm A) (pr : A → U) (x : A)
    (word : List (Signed I)) (h : Red word) :
    Red ((traceWord p x word).map (splitLabel pr)) := by
  induction word generalizing x with
  | nil => exact List.IsChain.nil
  | cons a word ih =>
    obtain ⟨i,b⟩ := a
    cases word with
    | nil => simp [Red, traceWord]
    | cons a word =>
      obtain ⟨j,c⟩ := a
      obtain ⟨h₁,h₂⟩ := List.isChain_cons_cons.mp h
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => h₁ (congrArg (fun z : I × U => z.1) e), ih _ h₂⟩

end Replay


section Independent

variable (I : Type*) (n : ℕ) (σ : ℕ → Bool) (k : ℕ)

/-- A comparison address consists of the relative level, the initial
symbol, and the prefix of the positive input. -/
abbrev Key := Σ j : Fin k, I × Ray (width n σ) j.val

abbrev Extra := (j : Fin k) → I × Ray (width n σ) j.val →
  Equiv.Perm (Fin (if σ j.val = σ (j.val + 1) then n else n+1))

/-- Project the independent coordinates to the requested permutation and
retain the unused components to certify uniformity. -/
def unpack : (Key I n σ k → ForestValue n) ≃
    TowerSample I (width n σ) k × Extra I n σ k where
  toFun g := (fun j z => (coord n (σ j.val) (σ (j.val+1)) (g ⟨j,z⟩)).1,
    fun j z => (coord n (σ j.val) (σ (j.val+1)) (g ⟨j,z⟩)).2)
  invFun p a := (coord n (σ a.1.val) (σ (a.1.val+1))).symm
    (p.1 a.1 a.2, p.2 a.1 a.2)
  left_inv g := by
    funext a
    exact Equiv.symm_apply_apply _ _
  right_inv p := by
    apply Prod.ext
    · funext j z
      exact congrArg Prod.fst (Equiv.apply_symm_apply _ (p.1 j z,p.2 j z))
    · funext j z
      exact congrArg Prod.snd (Equiv.apply_symm_apply _ (p.1 j z,p.2 j z))

def fresh (g : Key I n σ k → ForestValue n) : I → Equiv.Perm (Ray (width n σ) k) :=
  independentAction _ _ _ ((unpack I n σ k g).1)

variable {I n σ k}

theorem width_lower (n : ℕ) (σ : ℕ → Bool) (i : ℕ) : n ≤ width n σ i := by
  unfold width size
  split <;> omega

theorem width_q (n : ℕ) (σ : ℕ → Bool) (i : ℕ) :
    Rates.q (n+1) ≤ (width n σ i : ℝ) := by
  have h : (n : ℝ) ≤ width n σ i := by exact_mod_cast width_lower n σ i
  unfold Rates.q
  push_cast
  linarith

theorem fresh_bound [Fintype I] [DecidableEq I] (hn : 401 ≤ n+1) (σ : ℕ → Bool)
    (word : List (Signed I)) (hr : Red word) (hne : word ≠ []) (hl : word.length ≤ N)
    (x : Ray (width n σ) k) :
    uProb (fun g => readPerm (fresh I n σ k g) word x = x) ≤
      towerCoeff (Rates.θ (n+1)) N * Rates.β (n+1) ^ k := by
  let P (g : TowerSample I (width n σ) k) :=
    readPerm (independentAction I (width n σ) k g) word x = x
  have hh : uProb (fun g => readPerm (fresh I n σ k g) word x = x) = uProb P :=
    (uProb_equiv (unpack I n σ k) (fun z => P z.1)).trans (uProb_first P)
  rw [hh]
  apply independent_endpoint _ k N (Rates.θ_pos hn) _ _ word hr hne hl
  · intro i _
    have := width_lower n σ i
    omega
  · intro i _
    apply div_le_div_of_nonneg_left (by norm_num)
    · linarith [Rates.real_ge hn]
    · have h := width_q n σ i
      unfold Rates.q at h
      linarith

end Independent

section Matching

variable {I J : Type*}

private def pairing (key : J → I) (s : Set J) (hs : Set.InjOn key s) : ProbeMatching I J where
  right i := if h : ∃ j ∈ s, key j = i then some h.choose else none
  left j := if j ∈ s then some (key j) else none
  pair i j := by
    constructor
    · split
      · rename_i hx
        intro he
        have hj := Option.some.inj he
        subst j
        simp [hx.choose_spec.1,hx.choose_spec.2]
      · simp
    · intro he
      split at he
      · rename_i hj
        have hkey := Option.some.inj he
        have hx : ∃ l ∈ s, key l = i := ⟨j,hj,hkey⟩
        rw [dite_eq_left hx]
        exact congrArg some (hs hx.choose_spec.1 hj (hx.choose_spec.2.trans hkey.symm))
      · contradiction

def matching (key : J → I) (s : Set J) : ProbeMatching I J :=
  if h : Set.InjOn key s then pairing key s h
  else ⟨fun _ => none,fun _ => none,by simp⟩

theorem matching_mem {key : J → I} {s : Set J} (hs : Set.InjOn key s) {j : J}
    (hj : j ∈ s) : (matching key s).right (key j) = some j := by
  rw [(matching key s).pair]
  simp [matching, hs, pairing, hj]

theorem matching_none {key : J → I} {s : Set J} {i : I} (h : ∀ j ∈ s, key j ≠ i) :
    (matching key s).right i = none := by
  have h' : ¬ ∃ j ∈ s, key j = i := by
    rintro ⟨j,hj,he⟩
    exact h j hj he
  by_cases hs : Set.InjOn key s <;> simp [matching, hs, pairing, h']

end Matching

/-- The labels of a finite probing alphabet index distinct starting letters. -/
structure Query (I : Type*) (n R k : ℕ) (σ : ℕ → Bool) where
  root : I → Letter n (σ 0)
  inj : Function.Injective root
  bound : ∀ i, (root i).height + k ≤ R+1

namespace Query

variable {I : Type*} {t : ℕ}
variable (Q : Query I n R k σ)

abbrev law (D : Forest n R) (i : I) := action σ D k (Q.root i)

def label (i : Fin k) (z : I × Ray (width n σ) i.val) : Address n R :=
  ⟨σ (i.val+1),σ i.val,branch σ (Q.root z.1) i.val z.2,
    by rw [branch_height]; have := Q.bound z.1; omega⟩

theorem label_inj (i : Fin k) : Function.Injective (Q.label i) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  simp only [label, Address.mk.injEq, heq_eq_eq, true_and] at h
  have e := (branch_inj σ (Q.root a) (Q.root b) x y).mp h
  exact Prod.ext (Q.inj e.1) e.2

def readAt (i : Fin k) (v : Signed (I × Ray (width n σ) k)) : Address n R :=
  Q.label i (v.1.1,trunc i.isLt.le v.1.2)

theorem digit (D : Forest n R) (v : Signed (I × Ray (width n σ) k)) (i : Fin k) :
    Q.law D v.1.1 v.1.2 i =
      (coord n (σ i.val) (σ (i.val+1)) (D (Q.readAt i v))).1 (v.1.2 i) := by
  rw [law, action_digit]
  have hb : (branch σ (Q.root v.1.1) i.val (trunc i.isLt.le v.1.2)).height ≤ R := by
    rw [branch_height]
    have := Q.bound v.1.1
    omega
  simp only [table, value, hb, ↓reduceDIte, readAt, label]

abbrev tailSeq (σ : ℕ → Bool) (t : ℕ) (i : ℕ) := σ (t+i)

abbrev SKey (I : Type*) (n : ℕ) (σ : ℕ → Bool) {t k : ℕ} (_h : t ≤ k) :=
  Key (I × Ray (width n σ) t) n (tailSeq σ t) (k-t)

def level (_h : t ≤ k) (j : Fin (k-t)) : Fin k := ⟨t+j.val, by omega⟩

def fromKey (h : t ≤ k) (j : SKey I n σ h) : Address n R :=
  Q.label (level h j.1) (j.2.1.1, (Ray.split (width n σ) t j.1.val).symm (j.2.1.2,j.2.2))

theorem fromKey_inj (h : t ≤ k) {a b : SKey I n σ h}
    (hab : a.1 = b.1) (he : Q.fromKey h a = Q.fromKey h b) : a = b := by
  obtain ⟨i,⟨⟨a,x⟩,y⟩⟩ := a
  obtain ⟨j,⟨⟨b,u⟩,v⟩⟩ := b
  change i = j at hab
  subst j
  have hh := Q.label_inj (level h i) he
  have hk : (x,y) = (u,v) := (Ray.split (width n σ) t i.val).symm.injective
    (congrArg Prod.snd hh)
  obtain rfl : a = b := congrArg Prod.fst hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
  rfl

def suffixKey (h : t ≤ k) (j : Fin (k-t)) (v : Signed (I × Ray (width n σ) k)) :
    SKey I n σ h :=
  ⟨j,(v.1.1,trunc h v.1.2),trunc j.isLt.le (suffix h v.1.2)⟩

theorem fromKey_suffix (h : t ≤ k) (j : Fin (k-t))
    (v : Signed (I × Ray (width n σ) k)) :
    Q.fromKey h (suffixKey h j v) = Q.readAt (level h j) v := by
  apply congrArg (Q.label (level h j))
  apply Prod.ext
  · rfl
  · apply (Ray.split (width n σ) t j.val).injective
    exact Equiv.apply_symm_apply _ _

theorem suffix_edge (h : t ≤ k) (D : Forest n R) (g : SKey I n σ h → ForestValue n)
    (v : Signed (I × Ray (width n σ) k))
    (he : ∀ j, g (suffixKey h j v) = D (Q.readAt (level h j) v)) :
    fresh _ n (tailSeq σ t) (k-t) g (v.1.1,trunc h v.1.2) (suffix h v.1.2) =
      suffix h (Q.law D v.1.1 v.1.2) := by
  funext j
  rw [fresh, tower_digit]
  change (coord n (σ (t+j.val)) (σ (t+j.val+1)) (g (suffixKey h j v))).1
      (v.1.2 (level h j)) = Q.law D v.1.1 v.1.2 (level h j)
  rw [he j, Q.digit D v (level h j)]
  rfl

variable {m : ℕ}

def visited (u : List (Signed I)) (D : Forest n R) (x : Ray (width n σ) k)
    (i : Fin k) (a : Address n R) : Prop :=
  ∃ v ∈ traceWord (Q.law D) x u, Q.readAt i v = a

def past (u : List (Signed I)) (r : Fin m → Ray (width n σ) k)
    (D : Forest n R) (x : Ray (width n σ) k) (b : ℕ) (a : Address n R) : Prop :=
  (∃ j i, Q.visited u D (r j) i a) ∨ (∃ i : Fin k, i.val < b ∧ Q.visited u D x i a)

def stale (u : List (Signed I)) (r : Fin m → Ray (width n σ) k)
    (b : ℕ) (z : Forest n R × Ray (width n σ) k) : Prop :=
  ∃ i : Fin k, i.val = b ∧ ∃ a, Q.visited u z.1 z.2 i a ∧ Q.past u r z.1 z.2 b a

theorem law_tree (D : Forest n R) (u : List (Signed I)) :
    Ray.TreePerm (readPerm (Q.law D) u) := by
  induction u with
  | nil => exact Ray.TreePerm.refl
  | cons a u ih =>
    obtain ⟨i,b⟩ := a
    cases b
    · exact (action_tree σ D (Q.root i)).trans ih
    · exact (action_tree σ D (Q.root i)).symm.trans ih

def paths (D : Forest n R) (u : List (Signed I)) (a : Fin u.length) :
    ProbePath n R (width n σ) k :=
  path σ (Q.root u[a].1) (Q.bound _) ((readPerm (Q.law D) (u.take a.val)).trans
    (if u[a].2 then (Q.law D u[a].1).symm else Equiv.refl _))
    ((Q.law_tree D _).trans (by
      split
      · exact (action_tree σ D _).symm
      · exact Ray.TreePerm.refl))

theorem visit_path (D : Forest n R) (u : List (Signed I))
    (x : Ray (width n σ) k) {i : Fin k} {a : Address n R} (h : Q.visited u D x i a) :
    ∃ j, (Q.paths D u j).addr i x = a := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨l,b,he⟩ := List.append_of_mem hv
  obtain ⟨p,s,q,rfl,_,rfl,_⟩ := trace_split _ _ _ _ _ _ he
  refine ⟨⟨p.length,by simp⟩,?_⟩
  obtain ⟨y,b⟩ := s
  cases b <;> simp [paths, path, readAt, label, atVertex, source, List.getElem_append_right]

theorem stale_prob (u : List (Signed I)) (r : Fin m → Ray (width n σ) k)
    (D : Forest n R) (ht : t < k) (hn : 401 ≤ n+1) :
    uProb (fun x => Q.stale u r t (D,x)) ≤
      ((m : ℝ) + 1) * u.length ^ 2 * (Rates.q (n+1))⁻¹ ^ t := by
  refine le_trans ?_ (ProbePath.stale_bound (Q.paths D u) r ⟨t,ht⟩
    (Rates.q_pos hn) (fun i _ => width_q n σ i))
  apply uProb_mono
  rintro x ⟨i, rfl, a, hu, hp⟩
  obtain ⟨l,hl⟩ := Q.visit_path D u x hu
  rcases hp with ⟨j,b,hb⟩ | ⟨b,hb,hb'⟩
  · obtain ⟨l',hl'⟩ := Q.visit_path D u (r j) hb
    exact Or.inl ⟨l,l',b,j,hl.trans hl'.symm⟩
  · obtain ⟨l',hl'⟩ := Q.visit_path D u x hb'
    exact Or.inr ⟨l,l',b,hb,hl.trans hl'.symm⟩

section Compare

variable (h : t ≤ k) (u : List (Signed I))
  (r : Fin m → Ray (width n σ) k) (D : Forest n R) (x : Ray (width n σ) k)

/-- The fresh comparison swaps just the keys on the sampled trajectory. -/
def active : Set (SKey I n σ h) :=
  { j | ∃ v ∈ traceWord (Q.law D) x u, ∃ i, j = suffixKey h i v }

def Clear : Prop := ∀ b, t ≤ b → b < k → ¬ Q.stale u r b (D,x)

theorem active_inj (hc : Q.Clear (t := t) u r D x) :
    Set.InjOn (Q.fromKey h) (Q.active h u D x) := by
  rintro a ⟨v,hv,i,rfl⟩ b ⟨w,hw,j,rfl⟩ he
  apply Q.fromKey_inj h _ he
  rw [Q.fromKey_suffix, Q.fromKey_suffix] at he
  change i = j
  rcases lt_trichotomy i j with hij | hij | hij
  · apply False.elim
    refine hc _ (Nat.le_add_right t j.val) (level h j).isLt ?_
    exact ⟨level h j,rfl,_,⟨w,hw,rfl⟩,Or.inr ⟨level h i,
      Nat.add_lt_add_left hij t, v,hv,he⟩⟩
  · exact hij
  · apply False.elim
    refine hc _ (Nat.le_add_right t i.val) (level h i).isLt ?_
    exact ⟨level h i,rfl,_,⟨v,hv,rfl⟩,Or.inr ⟨level h j,
      Nat.add_lt_add_left hij t, w,hw,he.symm⟩⟩

def pairs := matching (Q.fromKey h) (Q.active h u D x)

theorem untouched (hc : Q.Clear (t := t) u r D x)
    (a : Address n R) (hp : Q.past u r D x t a) :
    (Q.pairs h u D x).right a = none := by
  apply matching_none
  rintro j ⟨v,hv,i,rfl⟩ he
  rw [Q.fromKey_suffix] at he
  refine hc _ (Nat.le_add_right t i.val) (level h i).isLt ?_
  refine ⟨level h i,rfl,a,⟨v,hv,he⟩,?_⟩
  rcases hp with hp | ⟨j,hj,hp⟩
  · exact Or.inl hp
  · exact Or.inr ⟨j,by omega,hp⟩

def current := (traceWord (Q.law D) x u).map (splitLabel (trunc h))

def plays (g : SKey I n σ h → ForestValue n) (v : List (Signed (I × Ray (width n σ) t))) :=
  readPerm (fresh _ n (tailSeq σ t) (k-t) g) v (suffix h x) = suffix h x

def returned : Prop := readPerm (Q.law D) u x = x

theorem replay (hc : Q.Clear (t := t) u r D x)
    (g : SKey I n σ h → ForestValue n) (hg : (Q.pairs h u D x).Agrees D g) :
    readPerm (fresh _ n (tailSeq σ t) (k-t) g) (Q.current h u D x) (suffix h x) =
      suffix h (readPerm (Q.law D) u x) ∧
    traceWord (fresh _ n (tailSeq σ t) (k-t) g) (suffix h x) (Q.current h u D x) =
      (traceWord (Q.law D) x u).map (splitRecord (trunc h) (suffix h)) := by
  apply trace_replay
  intro a ha
  apply Q.suffix_edge h D g
  intro j
  rw [← Q.fromKey_suffix h j a]
  exact hg _ _ (matching_mem (Q.active_inj h u r D x hc) ⟨a,ha,j,rfl⟩)

theorem plays_bound [Fintype I] (hn : 401 ≤ n+1) (hr : Red u)
    (hne : u ≠ []) (hl : u.length ≤ N) :
    uProb (fun g => plays h x g (Q.current h u D x)) ≤
      towerCoeff (Rates.θ (n+1)) N * Rates.β (n+1) ^ (k-t) := by
  have hred : Red (Q.current h u D x) := trace_split_red (Q.law D) (trunc h) x u hr
  have hnot : Q.current h u D x ≠ [] := by
    intro hnil
    have hh := congrArg List.length hnil
    simp [current, hne] at hh
  have hlen : (Q.current h u D x).length ≤ N := by simpa [current] using hl
  exact fresh_bound (n := n) (k := k-t) hn (tailSeq σ t)
    (Q.current h u D x) hred hnot hlen (suffix h x)

def before (b : ℕ) (z : Forest n R × Ray (width n σ) k) :=
  (∀ j, Q.returned u z.1 (r j)) ∧ (∀ c, b = c+1 → Q.stale u r c z)

end Compare
end Query
end Caprace.Probe
