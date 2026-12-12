import K2179.Rotations

/-!
# The subgroup fixing neighborhoods of the endpoints

We work on the split binary interval. Ordered finite prefix partitions
are exactly the full tree leaf lists. This gives a restriction theorem.
We then adjust the endpoint germs of a chart, compress a compact support
into a cylinder, and prove perfectness by the rotation pentagon.
-/

namespace K2179.Perfect

open K2179.Insert K2179.Rotations K2179.Rotations.Tree

/-! ## Finite ordered prefix partitions -/

def Before (u v : Word) : Prop := ∀ x y, Earlier (put u x) (put v y)

def Covers (l : List Word) : Prop := ∀ x, ∃ w ∈ l, ∃ y, x = put w y

theorem Covers.pos {l : List Word} (hc : Covers l) : 0 < l.length := by
  obtain ⟨w, hw, _⟩ := hc (fun _ => false)
  exact List.length_pos_of_mem hw

theorem earlier_irrefl (x : X) : ¬Earlier x x := by
  rintro ⟨i, _, hl, hr⟩
  rw [hl] at hr
  contradiction

theorem Before.cons {u v : Word} (b : Bool) : Before (b :: u) (b :: v) ↔ Before u v := by
  unfold Before
  simp only [put, earlier_cons]
  cases b <;> simp

theorem leaves_ordered (t : Tree) : t.leaves.Pairwise Before := by
  induction t with
  | leaf => simp [leaves]
  | node a b ha hb =>
    rw [leaves, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨ha.imp (fun {_ _} h => (Before.cons false).mpr h),
      hb.imp (fun {_ _} h => (Before.cons true).mpr h), ?_⟩
    intro u hu v hv x y
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
    exact (earlier_cons ..).mpr (Or.inl ⟨rfl, rfl⟩)

theorem empty_leaf {l : List Word} (hp : l.Pairwise Before) (he : [] ∈ l) :
    l = [[]] := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  cases s with
  | cons u s =>
    have h : Before u [] :=
      List.rel_of_pairwise_cons hp (List.mem_append.mpr (Or.inr (by simp)))
    exact (earlier_irrefl _ (h (fun _ => false) (put u (fun _ => false)))).elim
  | nil =>
    cases t with
    | nil => rfl
    | cons v t =>
      have h : Before [] v := List.rel_of_pairwise_cons hp (by simp)
      exact (earlier_irrefl _ (h (put v (fun _ => false)) (fun _ => false))).elim

theorem split_ordered {l : List Word} (hp : l.Pairwise Before) (he : [] ∉ l) :
    ∃ a b : List Word, l = a.map (List.cons false) ++ b.map (List.cons true) := by
  induction l with
  | nil => exact ⟨[], [], rfl⟩
  | cons u l ih =>
    obtain ⟨a, b, rfl⟩ := ih hp.of_cons (fun h => he (List.mem_cons_of_mem _ h))
    cases u with
    | nil => exact (he (by simp)).elim
    | cons c u =>
      cases c with
      | false => exact ⟨u :: a, b, rfl⟩
      | true =>
        cases a with
        | nil => exact ⟨[], u :: b, rfl⟩
        | cons v a =>
          have h : Before (true :: u) (false :: v) :=
            List.rel_of_pairwise_cons hp (by simp)
          have e := h (fun _ => false) (fun _ => false)
          simp [put, earlier_cons] at e

theorem covers_split {a b : List Word}
    (hc : Covers (a.map (List.cons false) ++ b.map (List.cons true))) :
    Covers a ∧ Covers b := by
  have h (c : Bool) (x : X) : ∃ w ∈ (if c then b else a), ∃ y, x = put w y := by
    obtain ⟨w, hw, y, he⟩ := hc (cons c x)
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨w, hm, rfl⟩ := List.mem_map.mp h
      have e : c = false := congrFun he 0
      subst c
      exact ⟨w, hm, y, funext fun i => congrFun he (i+1)⟩
    · obtain ⟨w, hm, rfl⟩ := List.mem_map.mp h
      have e : c = true := congrFun he 0
      subst c
      exact ⟨w, hm, y, funext fun i => congrFun he (i+1)⟩
  exact ⟨h false, h true⟩

theorem tree_of_partition {l : List Word} (hp : l.Pairwise Before) (hc : Covers l) :
    ∃ t : Tree, t.leaves = l := by
  have aux (n : ℕ) (l : List Word) (hp : l.Pairwise Before) (hc : Covers l) (hn : l.length ≤ n) :
      ∃ t : Tree, t.leaves = l := by
    induction n generalizing l with
    | zero => exact (Nat.not_lt_of_le hn hc.pos).elim
    | succ n ih =>
      by_cases he : [] ∈ l
      · exact ⟨leaf, (empty_leaf hp he).symm⟩
      obtain ⟨a, b, rfl⟩ := split_ordered hp he
      obtain ⟨ha, hb⟩ := covers_split hc
      have pa := ha.pos
      have pb := hb.pos
      simp only [List.length_append, List.length_map] at hn
      rw [List.pairwise_append, List.pairwise_map, List.pairwise_map] at hp
      obtain ⟨s, hs⟩ := ih a (hp.1.imp fun {_ _} h => (Before.cons false).mp h) ha (by omega)
      obtain ⟨t, ht⟩ := ih b (hp.2.1.imp fun {_ _} h => (Before.cons true).mp h) hb (by omega)
      exact ⟨node s t, by rw [leaves, hs, ht]⟩
  exact aux _ l hp hc le_rfl

def Increasing (g : Perm) : Prop := ∀ x y, Earlier x y → Earlier (g x) (g y)

def Affine (g : Perm) (p : Word) : Prop := ∃ v : Word, ∀ x, g (put p x) = put v x

def FinitePieces (g : Perm) : Prop := ∃ n : ℕ, ∀ p : Word, n ≤ p.length → Affine g p

def full : ℕ → Tree
  | 0 => leaf
  | n+1 => node (full n) (full n)

theorem full_length (n : ℕ) (w : Word) (hw : w ∈ (full n).leaves) : w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [full, leaves, List.mem_singleton] at hw
    rw [hw]
    rfl
  | succ n ih =>
    rw [full, leaves] at hw
    rcases List.mem_append.mp hw with h | h <;>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h <;> rw [List.length_cons, ih v hv]

theorem mem_of_pieces {g : Perm} (hi : Increasing g) (hf : FinitePieces g) : g ∈ F := by
  classical
  obtain ⟨n, hn⟩ := hf
  have act (w : Word) (hw : w ∈ (full n).leaves) :
      ∃ v : Word, ∀ x, g (put w x) = put v x := hn w (full_length n w hw).ge
  choose! q hq using act
  have hp : ((full n).leaves.map q).Pairwise Before := by
    apply List.pairwise_map.mpr
    refine (leaves_ordered _).imp_of_mem ?_
    intro a b ha hb hab x y
    rw [← hq a ha, ← hq b hb]
    exact hi _ _ (hab x y)
  have hc : Covers ((full n).leaves.map q) := by
    intro x
    obtain ⟨y, rfl⟩ := g.surjective x
    obtain ⟨w, hw, z, rfl⟩ := (full n).cover y
    exact ⟨q w, List.mem_map.mpr ⟨w, hw, rfl⟩, z, hq w hw z⟩
  obtain ⟨u, he⟩ := tree_of_partition hp hc
  apply mem_of_matches (t := full n) (u := u)
  intro x
  rw [he, List.map_map]
  exact List.map_eq_map_iff.mpr fun w hw => hq w hw x

/-! ## Finiteness of the pieces and the endpoint germs of every group element -/

def run (b : Bool) : ℕ → Word
  | 0 => []
  | n+1 => b :: run b n

theorem run_add (b : Bool) (m n : ℕ) : run b (m+n) = run b m ++ run b n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, run, run, ih, List.cons_append]

theorem run_length (b : Bool) (n : ℕ) : (run b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, List.length_cons, ih]

theorem put_run (b : Bool) (m n : ℕ) (x : X) :
    put (run b (m+n)) x = put (run b m) (put (run b n) x) := by
  rw [run_add, put_append]

theorem put_swap (b : Bool) (m n : ℕ) (x : X) :
    put (run b m) (put (run b n) x) = put (run b n) (put (run b m) x) := by
  rw [← put_run, Nat.add_comm, put_run]

def Germ (g : Perm) (b : Bool) : Prop := ∃ m n, ∀ x, g (put (run b m) x) = put (run b n) x

structure Good (g : Perm) : Prop where
  pieces : FinitePieces g
  inc : Increasing g
  germ : ∀ b, Germ g b

theorem Good.mul {g f : Perm} (hg : Good g) (hf : Good f) : Good (g * f) := by
  refine ⟨?_, fun x y h => hg.inc _ _ (hf.inc x y h), ?_⟩
  · obtain ⟨m, hm⟩ := hf.pieces
    obtain ⟨n, hn⟩ := hg.pieces
    refine ⟨m+n, fun p hp => ?_⟩
    obtain ⟨v, hv⟩ := hm (p.take m) (by simp only [List.length_take]; omega)
    obtain ⟨w, hw⟩ := hn (v ++ p.drop m) (by
      rw [List.length_append, List.length_drop]
      omega)
    refine ⟨w, fun x => ?_⟩
    change g (f (put p x)) = _
    rw [← List.take_append_drop m p, put_append, hv, ← put_append, hw]
  · intro b
    obtain ⟨i, j, hij⟩ := hf.germ b
    obtain ⟨k, l, hkl⟩ := hg.germ b
    refine ⟨i+k, l+j, fun x => ?_⟩
    change g (f (put (run b (i+k)) x)) = _
    rw [put_run, hij, put_swap, hkl, put_run]

theorem Good.right_child {g : Perm} (hg : Good g) : Good (right g) := by
  constructor
  · obtain ⟨n, hn⟩ := hg.pieces
    refine ⟨n+1, ?_⟩
    rintro (_ | ⟨_ | _, p⟩) hp
    · simp at hp
    · exact ⟨false :: p, fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := hn p (Nat.le_of_succ_le_succ hp)
      exact ⟨true :: v, fun x => by rw [put, right_one, hv, put]⟩
  · intro x y h
    obtain ⟨a, u, rfl⟩ := split_bit x
    obtain ⟨b, v, rfl⟩ := split_bit y
    cases a <;> cases b <;> simp [right_zero, right_one, earlier_cons] at h ⊢
    · exact h
    · exact hg.inc _ _ h
  · rintro (_ | _)
    · exact ⟨1, 1, fun _ => rfl⟩
    · obtain ⟨i, j, h⟩ := hg.germ true
      exact ⟨i+1, j+1, fun x => congrArg (cons true) (h x)⟩

theorem pieces_two {g : Perm} (h : ∀ a b, Affine g [a, b]) : FinitePieces g := by
  refine ⟨2, ?_⟩
  rintro (_ | ⟨a, _ | ⟨b, w⟩⟩) hp
  · simp at hp
  · simp at hp
  · obtain ⟨v, hv⟩ := h a b
    exact ⟨v ++ w, fun x => (hv (put w x)).trans (put_append _ _ _).symm⟩

theorem good_S : Good S := by
  refine ⟨pieces_two ?_, binaryShift_valid.inc false, ?_⟩
  · rintro (_ | _) (_ | _)
    · exact ⟨[false], fun _ => rfl⟩
    · exact ⟨[true, false], fun _ => rfl⟩
    · exact ⟨[true, true, false], fun _ => rfl⟩
    · exact ⟨[true, true, true], fun _ => rfl⟩
  · rintro (_ | _)
    · exact ⟨2, 1, fun _ => rfl⟩
    · exact ⟨1, 2, fun _ => rfl⟩

theorem good_S_inv : Good S.symm := by
  refine ⟨pieces_two ?_, binaryShift_valid.inc true, ?_⟩
  · rintro (_ | _) (_ | _)
    · exact ⟨[false, false, false], fun _ => rfl⟩
    · exact ⟨[false, false, true], fun _ => rfl⟩
    · exact ⟨[false, true], fun _ => rfl⟩
    · exact ⟨[true], fun _ => rfl⟩
  · rintro (_ | _)
    · exact ⟨1, 2, fun _ => rfl⟩
    · exact ⟨2, 1, fun _ => rfl⟩

theorem good_one : Good 1 :=
  ⟨⟨0, fun p _ => ⟨p, fun _ => rfl⟩⟩, fun _ _ h => h, fun _ => ⟨0, 0, fun _ => rfl⟩⟩

def regular : Subgroup Perm where
  carrier := {g | Good g ∧ Good g.symm}
  one_mem' := ⟨good_one, good_one⟩
  mul_mem' := fun {_ _} hg hf => ⟨hg.1.mul hf.1, hf.2.mul hg.2⟩
  inv_mem' := fun {_} hg => ⟨hg.2, hg.1⟩

theorem good {g : Perm} (hg : g ∈ F) : Good g := by
  have h : F ≤ regular := by
    unfold F
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨good_S, good_S_inv⟩, ⟨good_S.right_child, good_S_inv.right_child⟩⟩
  exact (h hg).1

theorem mem_iff {g : Perm} : g ∈ F ↔ Increasing g ∧ FinitePieces g :=
  ⟨fun hg => ⟨(good hg).inc, (good hg).pieces⟩, fun h => mem_of_pieces h.1 h.2⟩

/-! ## Restriction to a cylinder -/

theorem remove_prefix {w v : Word} {f : X → X} (h : ∀ x, put w x = put v (f x)) :
    ∃ r : Word, ∀ x, f x = put r x := by
  have h' : ∃ r, w = v ++ r := by
    rcases comparable (h (fun _ => false)) with a | ⟨r, hr⟩
    · exact a
    · cases r with
      | nil => exact ⟨[], by simpa using hr.symm⟩
      | cons a r =>
        have he := h (fun _ => !a)
        rw [hr, put_append] at he
        have bad : (!a) = a := congrFun (put_inj w he) 0
        cases a <;> cases bad
  obtain ⟨r, rfl⟩ := h'
  exact ⟨r, fun x => put_inj v ((h x).symm.trans (put_append _ _ x))⟩

/-- Both coordinate changes may use arbitrary prefixes. -/
theorem restrict_mem {g f : Perm} {u v : Word} (hg : g ∈ F)
    (he : ∀ x, g (put u x) = put v (f x)) : f ∈ F := by
  apply mem_of_pieces
  · intro x y h
    have e := (good hg).inc _ _ ((earlier_put u x y).mpr h)
    rw [he, he, earlier_put] at e
    exact e
  · obtain ⟨n, hn⟩ := (good hg).pieces
    refine ⟨n, fun p hp => ?_⟩
    obtain ⟨w, hw⟩ := hn (u ++ p) (by rw [List.length_append]; omega)
    apply remove_prefix (w := w) (v := v) (f := fun x => f (put p x))
    intro x
    rw [← hw, put_append, he]

def Supported (g : Perm) (u : Word) : Prop := ∀ x, (¬ ∃ y, x = put u y) → g x = x

theorem Supported.inv {g : Perm} {u : Word} (h : Supported g u) : Supported g.symm u := by
  intro x hx
  exact g.injective ((g.apply_symm_apply _).trans (h x hx).symm)

theorem Supported.inside {g : Perm} {u : Word} (h : Supported g u) (x : X) :
    ∃ y, g (put u x) = put u y := by
  by_contra hn
  exact hn ⟨x, g.injective (h _ hn)⟩

theorem restriction {g : Perm} {u : Word} (hg : g ∈ F) (ho : Supported g u) :
    ∃ f ∈ F, g = copy u f := by
  choose f hf using ho.inside
  choose j hj using ho.inv.inside
  have hfj (x : X) : j (f x) = x := by
    apply put_inj u
    rw [← hj, ← hf, g.symm_apply_apply]
  have hjf (x : X) : f (j x) = x := by
    apply put_inj u
    rw [← hf, ← hj, g.apply_symm_apply]
  let k : Perm := ⟨f, j, hfj, hjf⟩
  exact ⟨k, restrict_mem (f := k) hg hf, box_unique ⟨hf, ho⟩ (copy_box u k)⟩

/-! ## The endpoint-fixing subgroup -/

def Fixes (g : Perm) (b : Bool) (n : ℕ) : Prop := ∀ x, g (put (run b n) x) = put (run b n) x

theorem Fixes.mono {g : Perm} {b : Bool} {n m : ℕ} (h : Fixes g b n) (e : n ≤ m) :
    Fixes g b m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
  intro x
  rw [put_run]
  exact h _

def E : Subgroup Perm where
  carrier := {g | g ∈ F ∧ ∀ b, ∃ n, Fixes g b n}
  one_mem' := ⟨F.one_mem, fun _ => ⟨0, fun _ => rfl⟩⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨F.mul_mem hg.1 hh.1, fun b => ?_⟩
    obtain ⟨m, hm⟩ := hg.2 b
    obtain ⟨n, hn⟩ := hh.2 b
    refine ⟨max m n, fun x => ?_⟩
    change g (h (put (run b (max m n)) x)) = _
    rw [hn.mono (le_max_right m n) x, hm.mono (le_max_left m n) x]
  inv_mem' := by
    intro g hg
    refine ⟨F.inv_mem hg.1, fun b => ?_⟩
    obtain ⟨n, hn⟩ := hg.2 b
    exact ⟨n, fun x => g.injective ((g.apply_symm_apply _).trans (hn x).symm)⟩

theorem E_le : E ≤ F := fun _ hg => hg.1

theorem mixed_disjoint {u : Word} (hu : Interior u) (b : Bool) (k : ℕ)
    (hk : u.length ≤ k) (x y : X) : put u x ≠ put (run b k) y := by
  have hm : (!b) ∈ u := by cases b; exact hu.2; exact hu.1
  have no (n : ℕ) : (!b) ∉ run b n := by
    induction n with
    | zero => simp [run]
    | succ n ih => cases b <;> simp [run] <;> exact ih
  intro e
  rcases comparable e with ⟨r, hr⟩ | ⟨r, hr⟩
  · have len := congrArg List.length hr
    rw [List.length_append, run_length] at len
    have er : r = [] := List.length_eq_zero_iff.mp (by omega)
    rw [er, List.append_nil] at hr
    rw [hr] at hm
    exact no _ hm
  · apply no k
    rw [hr]
    exact List.mem_append.mpr (Or.inl hm)

theorem copy_E {u : Word} (hu : Interior u) {g : Perm} (hg : g ∈ F) : copy u g ∈ E := by
  refine ⟨copy_mem u hg, fun b => ⟨u.length, fun x => ?_⟩⟩
  apply (copy_box u g).2
  rintro ⟨y, he⟩
  exact mixed_disjoint hu b _ le_rfl _ _ he.symm

/-! ## Correction of the endpoint germs -/

theorem run_single (b : Bool) (n : ℕ) : Sends (run b (n+1)) [b] := by
  induction n with
  | zero => exact Sends.refl _
  | succ n ih => exact (ih.child b).trans (doubled b)

theorem run_chart (b : Bool) (m n : ℕ) : Sends (run b (m+1)) (run b (n+1)) :=
  (run_single b m).trans (run_single b n).symm

def Away (b : Bool) (n : ℕ) (x : X) : Prop := ¬ ∃ y, x = put (run b n) y

theorem opposite (b : Bool) (k n : ℕ) (x : X) :
    Away (!b) (k+1) (put (run b (n+1)) x) := by
  rintro ⟨y, h⟩
  have e : b = !b := congrFun h 0
  cases b <;> cases e

/-- Correct the chart near a single endpoint by precomposition, leaving
its values off the prescribed cylinder unchanged. -/
theorem correct {g : Perm} (hg : g ∈ F) (b : Bool) (k : ℕ) :
    ∃ h ∈ F, (∃ n, Fixes h b n) ∧ ∀ x, Away b (k+1) x → h x = g x := by
  obtain ⟨m, n, he⟩ := (good hg).germ b
  obtain ⟨f, hf, ha⟩ := run_chart b n m
  let c := run b (k+1)
  refine ⟨g * copy c f, F.mul_mem hg (copy_mem _ hf), ⟨k+1+(n+1), ?_⟩, ?_⟩
  · intro x
    change g (copy c f (put (run b (k+1+(n+1))) x)) = _
    rw [put_run]
    change g (copy c f (put c (put (run b (n+1)) x))) = put c (put (run b (n+1)) x)
    rw [(copy_box c f).1, ha]
    unfold c
    rw [← put_run, ← put_run, show k+1+(m+1) = m+(k+2) by omega,
      show k+1+(n+1) = n+(k+2) by omega, put_run b m (k+2), he, put_run b n (k+2)]
  · intro x hx
    exact congrArg g ((copy_box c f).2 x hx)

theorem adjust {g : Perm} (hg : g ∈ F) (k : ℕ) :
    ∃ h ∈ E, ∀ x, Away false (k+1) x → Away true (k+1) x → h x = g x := by
  obtain ⟨f, hf, ⟨n, hn⟩, hfg⟩ := correct hg false k
  obtain ⟨h, hh, ht, hhf⟩ := correct hf true k
  refine ⟨h, ⟨hh, ?_⟩, fun x h₀ h₁ => (hhf x h₁).trans (hfg x h₀)⟩
  rintro (_ | _)
  · refine ⟨n+1, fun x => ?_⟩
    exact (hhf _ (opposite false k n x)).trans (hn.mono (Nat.le_succ n) x)
  · exact ht

theorem transitive_E {u v : Word} (hu : Interior u) (hv : Interior v) :
    ∃ g ∈ E, ∀ x, g (put u x) = put v x := by
  obtain ⟨f, hf, he⟩ := transitive hu hv
  obtain ⟨g, hg, h⟩ := adjust hf u.length
  refine ⟨g, hg, fun x => ?_⟩
  have away (b : Bool) : Away b (u.length+1) (put u x) := by
    rintro ⟨y, hy⟩
    exact mixed_disjoint hu b _ (Nat.le_succ _) x y hy
  exact (h _ (away false) (away true)).trans (he x)

/-! ## Compression into an arbitrary interior cylinder -/

/-- The nth shift maps the left cylinder of depth n+1 to the left half.
On the right its action simply increases the depth by n. -/
theorem spread (n : ℕ) : ∃ f ∈ F,
    (∀ x, f (put (run false (n+1)) x) = cons false x) ∧
    (∀ m x, f (put (run true (m+1)) x) = put (run true (m+n+1)) x) := by
  induction n with
  | zero => exact ⟨1, F.one_mem, fun _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨f, hf, h₀, h₁⟩ := ih
    refine ⟨f * S, F.mul_mem hf shift_mem, fun x => ?_, fun m x => ?_⟩
    · exact h₀ x
    · rw [show m+(n+1)+1 = (m+1)+n+1 by omega]
      exact h₁ (m+1) x

theorem central (n : ℕ) : ∃ h ∈ F,
    ∀ x, Away false (n+2) x → Away true (n+2) x → ∃ y, h x = put [true, false] y := by
  obtain ⟨f, hf, h₀, h₁⟩ := spread (n+1)
  obtain ⟨g, hg, he⟩ := run_chart true (n+1+n) 0
  let h := right g * f
  have first (x : X) : h (put (run false (n+2)) x) = cons false x := by
    change right g (f (put (run false (n+1+1)) x)) = _
    rw [h₀, right_zero]
  have last (x : X) : h (put (run true (n+2)) x) = cons true (cons true x) := by
    change right g (f (put (run true (n+1+1)) x)) = _
    rw [h₁]
    exact congrArg (cons true) (he x)
  refine ⟨h, F.mul_mem (right_mem hg) hf, fun x hx₀ hx₁ => ?_⟩
  obtain ⟨a, y, hy⟩ := split_bit (h x)
  cases a
  · exact (hx₀ ⟨y, h.injective (hy.trans (first y).symm)⟩).elim
  · obtain ⟨b, z, rfl⟩ := split_bit y
    cases b
    · exact ⟨z, hy⟩
    · exact (hx₁ ⟨z, h.injective (hy.trans (last z).symm)⟩).elim

theorem compress_middle (n : ℕ) {u : Word} (hu : Interior u) :
    ∃ h ∈ E, ∀ x, Away false (n+2) x → Away true (n+2) x → ∃ y, h x = put u y := by
  obtain ⟨f, hf, hc⟩ := central n
  obtain ⟨g, hg, he⟩ := transitive (u := [true, false]) (by simp [Interior]) hu
  obtain ⟨h, hh, ha⟩ := adjust (F.mul_mem hg hf) (n+1)
  refine ⟨h, hh, fun x hx₀ hx₁ => ?_⟩
  obtain ⟨y, hy⟩ := hc x hx₀ hx₁
  exact ⟨y, (ha x hx₀ hx₁).trans ((congrArg g hy).trans (he y))⟩

theorem moving_away {g : Perm} {b : Bool} {n : ℕ} (h : Fixes g b n)
    {x : X} (hx : g x ≠ x) : Away b n x := by
  rintro ⟨y, rfl⟩
  exact hx (h y)

theorem compress {g : Perm} (hg : g ∈ E) {u : Word} (hu : Interior u) :
    ∃ h ∈ E, Supported (h * g * h⁻¹) u := by
  obtain ⟨m, hm⟩ := hg.2 false
  obtain ⟨n, hn⟩ := hg.2 true
  obtain ⟨h, hh, hc⟩ := compress_middle (m+n) hu
  refine ⟨h, hh, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := h.surjective x
  have he : g y = y := by
    by_contra hne
    exact hx (hc y (moving_away (hm.mono (by omega)) hne)
      (moving_away (hn.mono (by omega)) hne))
  change h (g (h.symm (h y))) = h y
  rw [h.symm_apply_apply, he]

theorem compress_copy {g : Perm} (hg : g ∈ E) {u : Word} (hu : Interior u) :
    ∃ h ∈ E, ∃ f ∈ F, h * g * h⁻¹ = copy u f := by
  obtain ⟨h, hh, ho⟩ := compress hg hu
  exact ⟨h, hh, restriction (E_le (E.mul_mem (E.mul_mem hh hg) (E.inv_mem hh))) ho⟩

/-! ## Perfectness -/

theorem conjugate_E {u v : Word} (hu : Interior u) (hv : Interior v) (f : Perm) :
    ∃ g ∈ E, copy v f = g * copy u f * g⁻¹ := by
  obtain ⟨g, hg, he⟩ := transitive_E hu hv
  exact ⟨g, hg, (copy_conjugate he f).symm⟩

theorem compact_rotation {u : Word} (hu : Interior u) : copy u S ∈ ⁅E, E⁆ :=
  pentagon_commutator (copy_E hu shift_mem)
    (conjugate_E hu (hu.append [true]) S)
    (conjugate_E hu (hu.append [false]) S) (copy_pentagon u)

theorem compact_copy {u : Word} (hu : Interior u) {g : Perm} (hg : g ∈ F) :
    copy u g ∈ ⁅E, E⁆ := by
  have h : F ≤ (⁅E, E⁆ : Subgroup Perm).comap (copy u) := by
    change Subgroup.closure ({S, right S} : Set Perm) ≤ _
    rw [Subgroup.closure_le]
    intro f hf
    change copy u f ∈ ⁅E, E⁆
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact compact_rotation hu
    · have e := compact_rotation (hu.append [true])
      rw [copy_append] at e
      exact e
  exact h hg

theorem perfect : ⁅E, E⁆ = E := by
  apply le_antisymm
  · exact (Subgroup.commutator_le_sup E E).trans (sup_le le_rfl le_rfl)
  · intro g hg
    have hi : Interior [false, true] := by simp [Interior]
    obtain ⟨h, hh, f, hf, he⟩ := compress_copy hg hi
    have hn := Subgroup.normalizer_commutator_ge_left E E hh
    apply (Subgroup.mem_normalizer_iff.mp hn g).mpr
    rw [he]
    exact compact_copy hi hf

/-- Transport to any interval chart given by an injective or noninjective
homomorphism of the ambient group. -/
theorem perfect_image {G : Type*} [Group G] (φ : Perm →* G) :
    ⁅E.map φ, E.map φ⁆ = E.map φ := by
  rw [← Subgroup.map_commutator, perfect]

end K2179.Perfect

#print axioms K2179.Perfect.mem_iff
#print axioms K2179.Perfect.restriction
#print axioms K2179.Perfect.transitive_E
#print axioms K2179.Perfect.compress_copy
#print axioms K2179.Perfect.compact_copy
#print axioms K2179.Perfect.perfect
#print axioms K2179.Perfect.perfect_image
