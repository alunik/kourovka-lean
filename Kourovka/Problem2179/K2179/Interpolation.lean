import K2179.Perfect
import K2179.UnitAction

/-!
# Interpolation on the split dyadic interval

Every interior dyadic cut has a left address and a right address. A
finite word of rotations can move this pair to the center. After doing
so at both the source and target, the remaining order map preserves
the two halves separately. This gives an induction on the number of
tests. A finite list of cuts also tests arbitrary output prefix depth.
-/

namespace K2179.Interpolation

open K2179.Insert K2179.Split K2179.Rotations K2179.Perfect

def lower (u : Word) : X := put u (cons false high)
def upper (u : Word) : X := put u (cons true low)

theorem boundary_tail {x : X} (hx : Boundary x) : Boundary (tail x) := by
  rw [← dyadic_iff, ← value_put_mem [x 0], dyadic_iff]
  change Boundary (cons (x 0) (tail x))
  rwa [eta]

theorem boundary_cases {x : X} (hx : Boundary x) :
    (x = low ∨ x = high) ∨ ∃ u : Word, x = lower u ∨ x = upper u := by
  rcases hx with h | h | ⟨y, hn, he⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · rcases earlier_total hn with h | h
    · obtain ⟨u, hu, _⟩ := fiber_pair h he
      exact Or.inr ⟨u, Or.inl hu⟩
    · obtain ⟨u, _, hu⟩ := fiber_pair h he.symm
      exact Or.inr ⟨u, Or.inr hu⟩

theorem inverse_inc {p : Perm} (hp : Increasing p) : Increasing p.symm :=
  (fromPerm_valid ⟨p, hp⟩).inc true

theorem end_fixed {p : Perm} (hp : Increasing p) {x : X} (hx : x = low ∨ x = high) :
    p x = x := by
  rcases hx with rfl | rfl
  · exact low_fixed (fromPerm_valid ⟨p, hp⟩) false
  · exact high_fixed (fromPerm_valid ⟨p, hp⟩) false

theorem boundary_image {p : Perm} (hp : Increasing p) {x : X} (hx : Boundary x) :
    Boundary (p x) := boundary_map (fromPerm_valid ⟨p, hp⟩) false hx

theorem image_cut {p : Perm} (hp : Increasing p) (u : Word) :
    ∃ v, p (lower u) = lower v ∧ p (upper u) = upper v := by
  have h : Earlier (lower u) (upper u) :=
    (earlier_put ..).mpr ((earlier_cons ..).mpr (Or.inl ⟨rfl, rfl⟩))
  have e : value (lower u) = value (upper u) := by
    apply (value_put_eq u).mpr
    simp [value_cons]
  exact fiber_pair (hp _ _ h) (preserves_fiber (fromPerm_valid ⟨p, hp⟩) false e)

def Centers (p : Perm) (u : Word) : Prop :=
  p (lower u) = lower [] ∧ p (upper u) = upper []

theorem center_child (a : Bool) : ∃ g ∈ F, Centers g [a] := by
  cases a
  · refine ⟨S, shift_mem, rfl, ?_⟩
    exact congrArg (cons true) (eta low)
  · refine ⟨S.symm, F.inv_mem shift_mem, ?_, rfl⟩
    exact congrArg (cons false) (eta high)

theorem center (u : Word) : ∃ g ∈ F, Centers g u := by
  induction u with
  | nil => exact ⟨1, F.one_mem, rfl, rfl⟩
  | cons a u ih =>
    obtain ⟨f, hf, h₁, h₂⟩ := ih
    obtain ⟨g, hg, k₁, k₂⟩ := center_child a
    have e₁ : copy [a] f (lower (a :: u)) = lower [a] :=
      ((copy_box [a] f).1 (lower u)).trans (congrArg (put [a]) h₁)
    have e₂ : copy [a] f (upper (a :: u)) = upper [a] :=
      ((copy_box [a] f).1 (upper u)).trans (congrArg (put [a]) h₂)
    exact ⟨g * copy [a] f, F.mul_mem hg (copy_mem [a] hf),
      (congrArg g e₁).trans k₁, (congrArg g e₂).trans k₂⟩

theorem Centers.inv {g : Perm} (h : Centers g []) : Centers g.symm [] := by
  constructor
  · exact g.injective ((g.apply_symm_apply _).trans h.1.symm)
  · exact g.injective ((g.apply_symm_apply _).trans h.2.symm)

theorem Centers.bit {q : Perm} (h : Centers q []) (hq : Increasing q) (b : Bool) (x : X) :
    q (cons b x) 0 = b := by
  cases b
  · apply lt_right_half
    have e := hq _ _ ((earlier_cons false true x low).mpr (Or.inl ⟨rfl, rfl⟩))
    change Earlier _ (q (upper [])) at e
    rwa [h.2] at e
  · apply gt_left_half
    have e := hq _ _ ((earlier_cons false true high x).mpr (Or.inl ⟨rfl, rfl⟩))
    change Earlier (q (lower [])) _ at e
    rwa [h.1] at e

def sectionMap (p : Perm) (a : Bool) (x : X) := tail (p (cons a x))

theorem Centers.action {q : Perm} (h : Centers q []) (hq : Increasing q) (b : Bool) (x : X) :
    q (cons b x) = cons b (sectionMap q b x) :=
  (eta _).symm.trans (congrArg (fun a => cons a (sectionMap q b x)) (h.bit hq b x))

theorem Centers.cancel {q : Perm} (h : Centers q []) (hq : Increasing q) (b : Bool) :
    Function.LeftInverse (sectionMap q.symm b) (sectionMap q b) := by
  intro x
  unfold sectionMap
  change tail (q.symm (cons b (sectionMap q b x))) = x
  rw [← h.action hq, q.symm_apply_apply]
  rfl

theorem child {q : Perm} (h : Centers q []) (hq : Increasing q) (b : Bool) :
    ∃ p : Perm, Increasing p ∧ ∀ x, q (cons b x) = cons b (p x) := by
  let p : Perm := ⟨sectionMap q b, sectionMap q.symm b, h.cancel hq b,
    h.inv.cancel (inverse_inc hq) b⟩
  refine ⟨p, ?_, h.action hq b⟩
  intro x y e
  have a := hq _ _ ((earlier_put [b] x y).mpr e)
  change Earlier (q (cons b x)) (q (cons b y)) at a
  rw [h.action hq, h.action hq] at a
  exact (earlier_put [b] _ _).mp a

def glue (g h : Perm) := left g * right h

theorem glue_zero (g h : Perm) (x : X) : glue g h (cons false x) = cons false (g x) := rfl
theorem glue_one (g h : Perm) (x : X) : glue g h (cons true x) = cons true (h x) := rfl

theorem glue_center {g h : Perm} (hg : g ∈ F) (hh : h ∈ F) : Centers (glue g h) [] :=
  ⟨congrArg (cons false) (end_fixed (good hg).inc (Or.inr rfl)),
   congrArg (cons true) (end_fixed (good hh).inc (Or.inl rfl))⟩

theorem normalize {p a b : Perm} {u v : Word} (ha : Centers a u) (hb : Centers b v)
    (h₁ : p (lower u) = lower v) (h₂ : p (upper u) = upper v) :
    Centers (b * p * a⁻¹) [] := by
  constructor
  · change b (p (a.symm (lower []))) = _
    rw [← ha.1, a.symm_apply_apply, h₁, hb.1, ha.1]
  · change b (p (a.symm (upper []))) = _
    rw [← ha.2, a.symm_apply_apply, h₂, hb.2, ha.2]

/-! ## Interpolation by induction on the list of tests -/

def Fits (p : Perm) (l : List X) := ∃ g ∈ F, ∀ x ∈ l, g x = p x

/-- In the centered problem a single shorter list suffices for both children.
At the removed test the center endpoints are fixed by every glued map. -/
theorem at_center {r : Perm} (hr : Increasing r) (hc : Centers r []) (l : List X)
    (ih : ∀ p : Perm, Increasing p → Fits p l) :
    ∃ f ∈ F, Centers f [] ∧ ∀ z, tail z ∈ l → f z = r z := by
  obtain ⟨p, hp, ep⟩ := child hc hr false
  obtain ⟨q, hq, eq⟩ := child hc hr true
  obtain ⟨g, hg, eg⟩ := ih p hp
  obtain ⟨h, hh, eh⟩ := ih q hq
  refine ⟨glue g h, F.mul_mem (left_mem hg) (right_mem hh), glue_center hg hh, ?_⟩
  intro z hz
  obtain ⟨b, y, rfl⟩ := split_bit z
  change y ∈ l at hz
  cases b
  · rw [glue_zero, eg y hz, ep]
  · rw [glue_one, eh y hz, eq]

theorem interpolate_perm {p : Perm} (hp : Increasing p) (l : List X)
    (hd : ∀ x ∈ l, Boundary x) : Fits p l := by
  have aux (n : ℕ) (p : Perm) (hp : Increasing p) (l : List X) (hn : l.length ≤ n)
      (hd : ∀ x ∈ l, Boundary x) : Fits p l := by
    induction n generalizing p l with
    | zero =>
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      exact ⟨1, F.one_mem, fun _ h => (List.not_mem_nil h).elim⟩
    | succ n ih =>
      cases l with
      | nil => exact ⟨1, F.one_mem, fun _ h => (List.not_mem_nil h).elim⟩
      | cons x l =>
        have hl : l.length ≤ n := Nat.le_of_succ_le_succ hn
        have hrest (y) (hy : y ∈ l) : Boundary y := hd _ (List.mem_cons_of_mem _ hy)
        rcases boundary_cases (hd x (by simp)) with he | ⟨u, hu⟩
        · obtain ⟨f, hf, e⟩ := ih p hp l hl hrest
          refine ⟨f, hf, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | h
          · exact (end_fixed (good hf).inc he).trans (end_fixed hp he).symm
          · exact e y h
        obtain ⟨v, hv₁, hv₂⟩ := image_cut hp u
        obtain ⟨a, ha, hca⟩ := center u
        obtain ⟨b, hb, hcb⟩ := center v
        let r : Perm := b * p * a⁻¹
        have hr : Increasing r :=
          fun _ _ h => (good hb).inc _ _ (hp _ _ (inverse_inc (good ha).inc _ _ h))
        have hc : Centers r [] := normalize hca hcb hv₁ hv₂
        let tests := l.map (fun y => tail (a y))
        have size : tests.length ≤ n := by simpa [tests] using hl
        have bd : ∀ y ∈ tests, Boundary y := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact boundary_tail (boundary_image (good ha).inc (hrest z hz))
        obtain ⟨f, hf, cf, ef⟩ := at_center hr hc tests (fun g hg => ih g hg tests size bd)
        refine ⟨b⁻¹ * f * a, F.mul_mem (F.mul_mem (F.inv_mem hb) hf) ha, fun y hy => ?_⟩
        have ey : f (a y) = r (a y) := by
          rcases List.mem_cons.mp hy with rfl | h
          · rcases hu with hu | hu
            · rw [hu, hca.1, cf.1, hc.1]
            · rw [hu, hca.2, cf.2, hc.2]
          · exact ef (a y) (List.mem_map.mpr ⟨y, h, rfl⟩)
        change b.symm (f (a y)) = p y
        rw [ey]
        change b.symm (b (p (a.symm (a y)))) = p y
        rw [a.symm_apply_apply, b.symm_apply_apply]
  exact aux l.length p hp l le_rfl hd

theorem interpolate {q : Pair} (hq : Valid q) (l : List X) (hd : ∀ x ∈ l, Boundary x) :
    ∃ f ∈ F, ∀ x ∈ l, f x = q false x :=
  interpolate_perm (p := perm hq) (hq.inc false) l hd

theorem interpolate_both {q : Pair} (hq : Valid q) (l r : List X)
    (hl : ∀ x ∈ l, Boundary x) (hr : ∀ x ∈ r, Boundary x) :
    ∃ f ∈ F, (∀ x ∈ l, f x = q false x) ∧ (∀ x ∈ r, f.symm x = q true x) := by
  have hd : ∀ x ∈ l ++ r.map (q true), Boundary x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hl x h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact boundary_map hq true (hr y hy)
  obtain ⟨f, hf, he⟩ := interpolate hq _ hd
  refine ⟨f, hf, fun x hx => he x (List.mem_append.mpr (Or.inl hx)), ?_⟩
  intro x hx
  apply f.injective
  rw [f.apply_symm_apply, he _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩)))]
  exact (hq.undo true x).symm

/-! ## Uniform approximation in both directions -/

/-- One test for each internal node of the complete tree of depth n. -/
def marks : ℕ → List X
  | 0 => []
  | n+1 => lower [] :: ((marks n).map (cons false) ++ (marks n).map (cons true))

theorem marks_boundary (n : ℕ) : ∀ x ∈ marks n, Boundary x := by
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    intro x hx
    rw [marks] at hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact boundary_cons false (Or.inr (Or.inl rfl) : Boundary high)
    rcases List.mem_append.mp h with k | k
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp k
      exact boundary_cons false (ih y hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp k
      exact boundary_cons true (ih y hy)

theorem root_test (x : X) : Earlier (lower []) x ↔ x 0 = true := by
  refine ⟨gt_left_half x, fun e => ?_⟩
  have h := (earlier_cons false (x 0) high (tail x)).mpr (Or.inl ⟨rfl, e⟩)
  rwa [eta] at h

theorem pass_marks (n : ℕ) (x y : X)
    (h : ∀ z ∈ marks n, Earlier z x ↔ Earlier z y) : Agree n x y := by
  induction n generalizing x y with
  | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have he := (root_test x).symm.trans ((h (lower []) (by simp [marks])).trans (root_test y))
    obtain ⟨a, u, rfl⟩ := split_bit x
    obtain ⟨b, v, rfl⟩ := split_bit y
    change a = true ↔ b = true at he
    have hab : a = b := by cases a <;> cases b <;> simp_all
    subst b
    apply (agree_cons ..).mpr
    refine ⟨rfl, ih u v ?_⟩
    intro z hz
    have hm : cons a z ∈ marks (n+1) := by
      rw [marks]
      apply List.mem_cons_of_mem
      apply List.mem_append.mpr
      cases a
      · exact Or.inl (List.mem_map.mpr ⟨z, hz, rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨z, hz, rfl⟩)
    exact (earlier_put [a] z u).symm.trans ((h _ hm).trans (earlier_put [a] z v))

theorem pull_test {p : Perm} (hp : Increasing p) (x z : X) :
    Earlier z (p x) ↔ Earlier (p.symm z) x := by
  constructor
  · intro h
    have e := inverse_inc hp _ _ h
    rwa [p.symm_apply_apply] at e
  · intro h
    have e := hp _ _ h
    rwa [p.apply_symm_apply] at e

theorem agree_from_inverse {p q : Perm} (hp : Increasing p) (hq : Increasing q)
    (n : ℕ) (h : ∀ z ∈ marks n, p.symm z = q.symm z) (x : X) :
    Agree n (p x) (q x) := by
  apply pass_marks
  intro z hz
  rw [pull_test hp, pull_test hq, h z hz]

def pairOf (f : Perm) : Pair
  | false => f
  | true => f.symm

theorem pairOf_valid {f : Perm} (hf : f ∈ F) : Valid (pairOf f) := by
  have he : pairOf f = fromPerm ⟨f, (good hf).inc⟩ := by funext b; cases b <;> rfl
  rw [he]
  exact fromPerm_valid _

/-- The same word interpolates all prescribed dyadic tests and agrees to any
given depth at every input, in both directions. -/
theorem approximate {q : Pair} (hq : Valid q) (l r : List X)
    (hl : ∀ x ∈ l, Boundary x) (hr : ∀ x ∈ r, Boundary x) (n : ℕ) :
    ∃ f ∈ F, (∀ x ∈ l, f x = q false x) ∧ (∀ x ∈ r, f.symm x = q true x) ∧
      Near n (pairOf f) q := by
  have append (s : List X) (hs : ∀ x ∈ s, Boundary x) :
      ∀ x ∈ s ++ marks n, Boundary x :=
    fun x hx => (List.mem_append.mp hx).elim (hs x) (marks_boundary n x)
  obtain ⟨f, hf, e, k⟩ := interpolate_both hq _ _ (append l hl) (append r hr)
  refine ⟨f, hf, fun x hx => e _ (List.mem_append.mpr (Or.inl hx)),
    fun x hx => k _ (List.mem_append.mpr (Or.inl hx)), ?_⟩
  rintro (_ | _) x
  · exact agree_from_inverse (p := f) (q := perm hq) (good hf).inc (hq.inc false) n
      (fun z hz => k z (List.mem_append.mpr (Or.inr hz))) x
  · exact agree_from_inverse (p := f.symm) (q := (perm hq).symm)
      (inverse_inc (good hf).inc) (hq.inc true) n
      (fun z hz => e z (List.mem_append.mpr (Or.inr hz))) x

theorem dense {q : Pair} (hq : Valid q) (n : ℕ) : ∃ f ∈ F, Near n (pairOf f) q := by
  obtain ⟨f, hf, _, _, hn⟩ := approximate hq [] [] (by simp) (by simp) n
  exact ⟨f, hf, hn⟩

/-! ## Ordered tuples of cuts, with no prior map supplied -/

def BeforeCut (u v : Word) : Prop := Earlier (lower u) (lower v)

def Carries (g : Perm) (l r : List Word) : Prop :=
  ∀ (k : ℕ) (hl : k < l.length) (hr : k < r.length),
    g (lower l[k]) = lower r[k] ∧ g (upper l[k]) = upper r[k]

/-- Once the first cut is centered, all the others are in the right child. -/
theorem center_first (u : Word) (l : List Word) (ho : (u :: l).Pairwise BeforeCut) :
    ∃ a ∈ F, Centers a u ∧ ∃ d : Word → Word, (l.map d).Pairwise BeforeCut ∧
      ∀ w ∈ l, a (lower w) = cons true (lower (d w)) ∧
        a (upper w) = cons true (upper (d w)) := by
  classical
  obtain ⟨a, ha, hc⟩ := center u
  have hi := (good ha).inc
  have h (w : Word) (hw : w ∈ l) :
      ∃ v, a (lower w) = cons true (lower v) ∧ a (upper w) = cons true (upper v) := by
    have he := hi _ _ (List.rel_of_pairwise_cons ho hw)
    obtain ⟨v, e₁, e₂⟩ := image_cut hi w
    rw [hc.1, e₁] at he
    have ht := gt_left_half _ he
    cases v with
    | nil =>
      change false = true at ht
      contradiction
    | cons b v =>
      change b = true at ht
      subst b
      exact ⟨v, e₁, e₂⟩
  choose! d hd using h
  refine ⟨a, ha, hc, d, List.pairwise_map.mpr ?_, hd⟩
  refine ho.of_cons.imp_of_mem ?_
  intro x y hx hy hxy
  have he := hi _ _ hxy
  rw [(hd x hx).1, (hd y hy).1] at he
  exact (earlier_put [true] _ _).mp he

theorem uncenter {a b p : Perm} {x y x' y' : X} (ha : a x = x') (hb : b y = y')
    (h : p x' = y') : (b⁻¹ * p * a) x = y := by
  change b.symm (p (a x)) = y
  rw [ha, h, ← hb, b.symm_apply_apply]

theorem ordered_cuts (l r : List Word) (hl : l.Pairwise BeforeCut) (hr : r.Pairwise BeforeCut)
    (hlen : l.length = r.length) : ∃ g ∈ F, Carries g l r := by
  have aux (n : ℕ) (l r : List Word) (hl : l.Pairwise BeforeCut) (hr : r.Pairwise BeforeCut)
      (hlen : l.length = r.length) (hn : l.length ≤ n) : ∃ g ∈ F, Carries g l r := by
    induction n generalizing l r with
    | zero => exact ⟨1, F.one_mem, fun _ hk _ => False.elim (by omega)⟩
    | succ n ih =>
      cases l with
      | nil => exact ⟨1, F.one_mem, fun k hk _ => (Nat.not_lt_zero k hk).elim⟩
      | cons u l =>
        cases r with
        | nil => simp at hlen
        | cons v r =>
          obtain ⟨a, ha, ca, d, hd, ed⟩ := center_first u l hl
          obtain ⟨b, hb, cb, e, he, ee⟩ := center_first v r hr
          obtain ⟨f, hf, h⟩ := ih (l.map d) (r.map e) hd he (by simpa using hlen)
            (by simpa using hn)
          refine ⟨b⁻¹ * right f * a, F.mul_mem (F.mul_mem (F.inv_mem hb) (right_mem hf)) ha, ?_⟩
          rintro (_ | k) hk hj
          · have cf : Centers (right f) [] :=
              ⟨rfl, congrArg (cons true) (end_fixed (good hf).inc (Or.inl rfl))⟩
            exact ⟨uncenter ca.1 cb.1 cf.1, uncenter ca.2 cb.2 cf.2⟩
          · have kl : k < l.length := Nat.lt_of_succ_lt_succ hk
            have kr : k < r.length := Nat.lt_of_succ_lt_succ hj
            have eh := h k (by simpa using kl) (by simpa using kr)
            simp only [List.getElem_map] at eh
            have hx := ed l[k] (List.getElem_mem kl)
            have hy := ee r[k] (List.getElem_mem kr)
            exact ⟨uncenter (p := right f) hx.1 hy.1 (congrArg (cons true) eh.1),
              uncenter (p := right f) hx.2 hy.2 (congrArg (cons true) eh.2)⟩
  exact aux l.length l r hl hr hlen le_rfl

theorem cuts_bound (l : List Word) : ∃ n, ∀ w ∈ l, w.length ≤ n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons u l ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max u.length n, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | h
    · exact le_max_left _ _
    · exact le_trans (hn _ h) (le_max_right _ _)

theorem cut_away {u : Word} {n : ℕ} (hu : u.length ≤ n) (b : Bool) :
    Away b (n+2) (lower u) ∧ Away b (n+2) (upper u) := by
  have hl : lower u = put (u ++ [false, true]) high := by
    rw [put_append]
    exact congrArg (fun y => put u (cons false y)) (eta high).symm
  have hr : upper u = put (u ++ [true, false]) low := by
    rw [put_append]
    exact congrArg (fun y => put u (cons true y)) (eta low).symm
  rw [hl, hr]
  constructor
  · rintro ⟨y, hy⟩
    exact mixed_disjoint (u := u ++ [false, true]) (by simp [Interior]) b (n+2)
      (by simp [hu]) high y hy
  · rintro ⟨y, hy⟩
    exact mixed_disjoint (u := u ++ [true, false]) (by simp [Interior]) b (n+2)
      (by simp [hu]) low y hy

theorem ordered_compact (l r : List Word) (hl : l.Pairwise BeforeCut) (hr : r.Pairwise BeforeCut)
    (hlen : l.length = r.length) : ∃ g ∈ E, Carries g l r := by
  obtain ⟨f, hf, e⟩ := ordered_cuts l r hl hr hlen
  obtain ⟨n, hn⟩ := cuts_bound l
  obtain ⟨g, hg, ha⟩ := adjust hf (n+1)
  refine ⟨g, hg, fun k h₁ h₂ => ?_⟩
  have hit := cut_away (hn l[k] (List.getElem_mem h₁))
  exact ⟨(ha _ (hit false).1 (hit true).1).trans (e k h₁ h₂).1,
         (ha _ (hit false).2 (hit true).2).trans (e k h₁ h₂).2⟩

def InteriorDyadic (x : ℝ) : Prop := 0 < x ∧ x < 1 ∧ x ∈ K2179.Charts.dyad

theorem code_real {x : ℝ} (h : InteriorDyadic x) : ∃ u, value (lower u) = x := by
  let t : unitInterval := ⟨x, h.1.le, h.2.1.le⟩
  obtain ⟨a, ha, b, hab, he⟩ := left_address (t := t) h.1 h.2.1 h.2.2
  obtain ⟨u, hu, _⟩ := fiber_pair hab he
  refine ⟨u, ?_⟩
  change a = lower u at hu
  exact (congrArg value hu.symm).trans (congrArg Subtype.val ha)

theorem code_list (l : List ℝ) (hl : l.Pairwise (· < ·)) (hd : ∀ x ∈ l, InteriorDyadic x) :
    ∃ d : ℝ → Word, (l.map d).Pairwise BeforeCut ∧ ∀ x ∈ l, value (lower (d x)) = x := by
  classical
  choose! d e using fun x hx => code_real (hd x hx)
  refine ⟨d, List.pairwise_map.mpr ?_, e⟩
  refine hl.imp_of_mem ?_
  intro a b ha hb hab
  apply earlier_of_lt
  rw [e a ha, e b hb]
  exact hab

/-- Ordered dyadic tuples in the real unit interval can be matched by an
element fixing neighborhoods of both ends. -/
theorem ordered_dyadics (l r : List ℝ) (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·))
    (dl : ∀ x ∈ l, InteriorDyadic x) (dr : ∀ x ∈ r, InteriorDyadic x)
    (hlen : l.length = r.length) :
    ∃ g : orderPerm, g.val ∈ E ∧ ∀ (k : ℕ) (hk : k < l.length) (hj : k < r.length),
      toLine g l[k] = r[k] := by
  obtain ⟨d, hd, ed⟩ := code_list l hl dl
  obtain ⟨e, he, ee⟩ := code_list r hr dr
  obtain ⟨g, hg, h⟩ := ordered_compact _ _ hd he (by simpa using hlen)
  let p : orderPerm := ⟨g, (good (E_le hg)).inc⟩
  refine ⟨p, hg, fun k hk hj => ?_⟩
  have ha := (h k (by simpa using hk) (by simpa using hj)).1
  simp only [List.getElem_map] at ha
  rw [← ed _ (List.getElem_mem hk), toLine_value]
  exact (congrArg value ha).trans (ee _ (List.getElem_mem hj))

end K2179.Interpolation

#print axioms K2179.Interpolation.interpolate_both
#print axioms K2179.Interpolation.approximate
#print axioms K2179.Interpolation.dense
#print axioms K2179.Interpolation.ordered_compact
#print axioms K2179.Interpolation.ordered_dyadics
