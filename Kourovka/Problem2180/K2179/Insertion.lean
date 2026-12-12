import Mathlib

/-!
# Signed insertion into binary cylinders and extraction by a shift

The two directions of a map are kept together. Agreement at depth n means agreement
on the first n output bits, everywhere, in *both* directions. This formulation
proves the contraction argument bit by bit, without choosing a real-valued metric.
-/

namespace K2179.Insert

abbrev X := ℕ → Bool
abbrev Pair := Bool → X → X
abbrev Word := List Bool

def cons (a : Bool) (x : X) : X
  | 0 => a
  | n + 1 => x n

def tail (x : X) : X := fun n => x (n + 1)

@[simp] theorem eta (x : X) : cons (x 0) (tail x) = x := by
  funext n
  cases n <;> rfl

def put : Word → X → X
  | [], x => x
  | a :: w, x => cons a (put w x)

@[simp] theorem put_append (u v : Word) (x : X) :
    put (u ++ v) x = put u (put v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, put, ih]

def Agree (n : ℕ) (x y : X) : Prop := ∀ i, i < n → x i = y i

theorem Agree.symm {n : ℕ} {x y : X} (h : Agree n x y) : Agree n y x :=
  fun i hi => (h i hi).symm

theorem agree_cons (n : ℕ) (a b : Bool) (x y : X) :
    Agree (n+1) (cons a x) (cons b y) ↔ a = b ∧ Agree n x y := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨hab, h⟩ (_ | i) hi
    · exact hab
    · exact h i (Nat.lt_of_succ_lt_succ hi)

theorem Agree.put_left {n : ℕ} {x y : X} (h : Agree n x y) (u : Word) :
    Agree (n + u.length) (put u x) (put u y) := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    rw [List.length_cons, ← Nat.add_assoc, put, put, agree_cons]
    exact ⟨rfl, ih⟩

theorem Agree.weaken {m n : ℕ} {x y : X} (h : Agree n x y) (hm : m ≤ n) :
    Agree m x y := fun i hi => h i (lt_of_lt_of_le hi hm)

theorem same_head {u : Word} {x y : X} {n : ℕ}
    (h : Agree (n + u.length) (put u x) y) :
    ∃ z, y = put u z ∧ Agree n x z := by
  induction u generalizing y with
  | nil => exact ⟨y, rfl, h⟩
  | cons a u ih =>
    have hy : Agree (n + u.length + 1) (cons a (put u x)) (cons (y 0) (tail y)) := by
      rw [eta]
      rw [List.length_cons, ← Nat.add_assoc] at h
      exact h
    obtain ⟨ha, ht⟩ := (agree_cons _ _ _ _ _).mp hy
    obtain ⟨z, hz, h'⟩ := ih ht
    refine ⟨z, ?_, h'⟩
    rw [put, ha, ← hz, eta]

theorem put_inj (u : Word) : Function.Injective (put u) := by
  induction u with
  | nil => exact fun _ _ h => h
  | cons a u ih =>
    intro x y h
    apply ih
    funext i
    exact congrFun h (i+1)

def Earlier (x y : X) : Prop :=
  ∃ i, Agree i x y ∧ x i = false ∧ y i = true

theorem earlier_cons (a b : Bool) (x y : X) :
    Earlier (cons a x) (cons b y) ↔ (a = false ∧ b = true) ∨ (a = b ∧ Earlier x y) := by
  constructor
  · rintro ⟨_ | i, h, hl, hr⟩
    · exact Or.inl ⟨hl, hr⟩
    · obtain ⟨he, ht⟩ := (agree_cons _ _ _ _ _).mp h
      exact Or.inr ⟨he, i, ht, hl, hr⟩
  · rintro (⟨hl, hr⟩ | ⟨ha, i, h, hl, hr⟩)
    · exact ⟨0, fun j hj => False.elim (Nat.not_lt_zero j hj), hl, hr⟩
    · exact ⟨i+1, (agree_cons _ _ _ _ _).mpr ⟨ha, h⟩, hl, hr⟩

theorem earlier_put (u : Word) (x y : X) :
    Earlier (put u x) (put u y) ↔ Earlier x y := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [put, put, earlier_cons, ih]
    cases a <;> simp

theorem earlier_replace {u : Word} {x y : X} (h : ¬ ∃ z, y = put u z) (z : X) :
    (Earlier (put u x) y ↔ Earlier (put u z) y) ∧
    (Earlier y (put u x) ↔ Earlier y (put u z)) := by
  induction u generalizing y with
  | nil => exact (h ⟨y, rfl⟩).elim
  | cons a u ih =>
    by_cases he : a = y 0
    · have hh : ¬ ∃ t, tail y = put u t := by
        rintro ⟨t, ht⟩
        exact h ⟨t, by rw [put, he, ← ht, eta]⟩
      obtain ⟨hl, hr⟩ := ih hh
      rw [put, put, he]
      constructor
      · conv_lhs => rhs; rw [← eta y]
        conv_rhs => rhs; rw [← eta y]
        rw [earlier_cons, earlier_cons, hl]
      · conv_lhs => lhs; rw [← eta y]
        conv_rhs => lhs; rw [← eta y]
        rw [earlier_cons, earlier_cons, hr]
    · rw [put, put]
      constructor
      · conv_lhs => rhs; rw [← eta y]
        conv_rhs => rhs; rw [← eta y]
        simp only [earlier_cons, he, false_and]
      · conv_lhs => lhs; rw [← eta y]
        conv_rhs => lhs; rw [← eta y]
        simp only [earlier_cons, Ne.symm he, false_and]

def Near (n : ℕ) (f g : Pair) : Prop := ∀ b x, Agree n (f b x) (g b x)

/-- Prefix neighborhoods are a neighborhood base on the binary space. -/
structure Valid (f : Pair) : Prop where
  undo : ∀ b x, f (!b) (f b x) = x
  cont : ∀ b x n, ∃ m, ∀ y, Agree m x y → Agree n (f b x) (f b y)
  inc : ∀ b x y, Earlier x y → Earlier (f b x) (f b y)

def blank : Pair := fun _ x => x

theorem blank_valid : Valid blank :=
  ⟨fun _ _ => rfl, fun _ _ n => ⟨n, fun _ h => h⟩, fun _ _ _ h => h⟩

/-- Taking an arbitrary number of steps from the identity. -/
def approx (T : Pair → Pair) : ℕ → Pair
  | 0 => blank
  | n+1 => T (approx T n)

def limit (T : Pair → Pair) : Pair := fun b x i => approx T (i+1) b x i

def Shrinks (T : Pair → Pair) : Prop :=
  ∀ (n : ℕ) (f g : Pair), Near n f g → Near (n+1) (T f) (T g)

theorem near_approx {T : Pair → Pair} (hT : Shrinks T) {n k m : ℕ}
    (hk : n ≤ k) (hm : n ≤ m) : Near n (approx T k) (approx T m) := by
  induction n generalizing k m with
  | zero => exact fun _ _ i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases m with
      | zero => omega
      | succ m =>
        exact hT _ _ _ (ih (Nat.le_of_succ_le_succ hk) (Nat.le_of_succ_le_succ hm))

theorem near_limit {T : Pair → Pair} (hT : Shrinks T) {n k : ℕ} (hk : n ≤ k) :
    Near n (limit T) (approx T k) :=
  fun b x i hi => near_approx hT (le_refl (i+1)) (le_trans hi hk) b x i (Nat.lt_succ_self _)

theorem fixed {T : Pair → Pair} (hT : Shrinks T) : T (limit T) = limit T := by
  funext b x i
  exact hT i _ _ (near_limit hT (le_refl i)) b x i (Nat.lt_succ_self _)

theorem unique {T : Pair → Pair} (hT : Shrinks T) {f : Pair} (hf : T f = f) :
    f = limit T := by
  have a (n : ℕ) : Near n f (limit T) := by
    induction n with
    | zero => exact fun _ _ i hi => (Nat.not_lt_zero i hi).elim
    | succ n ih =>
      have b := hT n _ _ ih
      rwa [hf, fixed hT] at b
  funext b x i
  exact a (i+1) b x i (Nat.lt_succ_self _)

theorem limit_valid {T : Pair → Pair} (hT : Shrinks T)
    (hV : ∀ f, Valid f → Valid (T f)) : Valid (limit T) := by
  have v (n : ℕ) : Valid (approx T n) := by
    induction n with
    | zero => exact blank_valid
    | succ n ih => exact hV _ ih
  have undo : ∀ b x, limit T (!b) (limit T b x) = x := by
    intro b x
    funext i
    obtain ⟨m, hm⟩ := (v (i+1)).cont (!b) (limit T b x) (i+1)
    let k := max m (i+1)
    have h : Agree m (limit T b x) (approx T k b x) :=
      near_limit hT (le_max_left _ _) b x
    calc
      _ = approx T (i+1) (!b) (limit T b x) i :=
        near_limit hT (le_refl (i+1)) _ _ _ (Nat.lt_succ_self _)
      _ = approx T (i+1) (!b) (approx T k b x) i := hm _ h _ (Nat.lt_succ_self _)
      _ = approx T k (!b) (approx T k b x) i :=
        near_approx hT (le_refl (i+1)) (le_max_right _ _) _ _ _ (Nat.lt_succ_self _)
      _ = x i := congrFun ((v k).undo b x) i
  refine ⟨undo, ?_, ?_⟩
  · intro b x n
    obtain ⟨m, hm⟩ := (v n).cont b x n
    refine ⟨m, fun y h i hi => ?_⟩
    exact (near_limit hT (le_refl n) b x i hi).trans
      ((hm y h i hi).trans (near_limit hT (le_refl n) b y i hi).symm)
  · intro b x y hxy
    have ne : limit T b x ≠ limit T b y := by
      intro eq
      have he : x = y := (undo b x).symm.trans ((congrArg (limit T (!b)) eq).trans (undo b y))
      obtain ⟨i, _, hx, hy⟩ := hxy
      rw [he, hy] at hx
      contradiction
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    obtain ⟨i, hp, hx, hy⟩ := (v (j+1)).inc b x y hxy
    have ax := near_limit hT (le_refl (j+1)) b x
    have ay := near_limit hT (le_refl (j+1)) b y
    have hi : i < j+1 := by
      by_contra hc
      exact hj ((ax j (Nat.lt_succ_self _)).trans ((hp j (by omega)).trans
        (ay j (Nat.lt_succ_self _)).symm))
    exact ⟨i, fun k hk => (ax k (by omega)).trans
      ((hp k hk).trans (ay k (by omega)).symm), (ax i hi).trans hx, (ay i hi).trans hy⟩

/-! ## Disjoint packing -/

variable {ι : Type*}

/-- This condition says the listed binary cylinders are pairwise disjoint. -/
def Sep (d : ι → Word) : Prop :=
  ∀ i j x y, put (d i) x = put (d j) y → i = j

def Hit (d : ι → Word) (x : X) : Prop := ∃ i y, x = put (d i) y

noncomputable def pack (d : ι → Word) (F : ι → Pair) : Pair := by
  classical
  exact fun b x =>
    if h : Hit d x then
      put (d h.choose) (F h.choose b h.choose_spec.choose)
    else x

theorem pack_out {d : ι → Word} {x : X} (hx : ¬Hit d x) (F : ι → Pair) (b : Bool) :
    pack d F b x = x := by
  classical
  simp only [pack, dite_eq_right hx]

theorem pack_in {d : ι → Word} (hd : Sep d) (F : ι → Pair) (b : Bool) (i : ι) (x : X) :
    pack d F b (put (d i) x) = put (d i) (F i b x) := by
  classical
  have hit : Hit d (put (d i) x) := ⟨i, x, rfl⟩
  have eq := hit.choose_spec.choose_spec
  change put (d i) x = put (d hit.choose) hit.choose_spec.choose at eq
  have hi := hd _ _ _ _ eq
  have hx : x = hit.choose_spec.choose := put_inj (d i)
    (eq.trans (congrArg (fun j => put (d j) hit.choose_spec.choose) hi.symm))
  simp only [pack, dite_eq_left hit]
  exact congrArg₂ (fun j y => put (d j) (F j b y)) hi.symm hx.symm

theorem pack_valid {d : ι → Word} (hd : Sep d) {F : ι → Pair}
    (hF : ∀ i, Valid (F i)) : Valid (pack d F) := by
  classical
  constructor
  · intro b x
    by_cases h : Hit d x
    · obtain ⟨i, y, rfl⟩ := h
      rw [pack_in hd, pack_in hd, (hF i).undo]
    · rw [pack_out h, pack_out h]
  · intro b x n
    by_cases h : Hit d x
    · obtain ⟨i, x, rfl⟩ := h
      obtain ⟨m, hm⟩ := (hF i).cont b x n
      refine ⟨m + (d i).length, fun y hy => ?_⟩
      obtain ⟨z, rfl, hz⟩ := same_head hy
      rw [pack_in hd, pack_in hd]
      exact ((hm _ hz).put_left (d i)).weaken (Nat.le_add_right _ _)
    · refine ⟨n, fun y hy => ?_⟩
      rw [pack_out h]
      by_cases h' : Hit d y
      · obtain ⟨i, z, rfl⟩ := h'
        have hn : n ≤ (d i).length := by
          by_contra hn
          obtain ⟨t, ht, _⟩ := same_head (u := d i) (n := 0) (hy.symm.weaken (by omega))
          exact h ⟨i, t, ht⟩
        rw [pack_in hd]
        have hz : Agree 0 z (F i b z) := fun _ hi => (Nat.not_lt_zero _ hi).elim
        exact fun k hk => (hy k hk).trans (hz.put_left (d i) k (by omega))
      · rwa [pack_out h']
  · intro b x y hxy
    by_cases hx : Hit d x
    · obtain ⟨i, x, rfl⟩ := hx
      rw [pack_in hd]
      by_cases h : ∃ z, y = put (d i) z
      · obtain ⟨z, rfl⟩ := h
        rw [pack_in hd, earlier_put]
        exact (hF i).inc _ _ _ ((earlier_put _ _ _).mp hxy)
      · have a := (earlier_replace (x := x) h (F i b x)).1.mp hxy
        by_cases hy : Hit d y
        · obtain ⟨j, z, rfl⟩ := hy
          have hh : ¬ ∃ t, put (d i) (F i b x) = put (d j) t := by
            rintro ⟨t, ht⟩
            have eq := hd _ _ _ _ ht
            exact h ⟨z, by rw [eq]⟩
          rw [pack_in hd]
          exact (earlier_replace (x := z) hh _).2.mp a
        · rwa [pack_out hy]
    · rw [pack_out hx]
      by_cases hy : Hit d y
      · obtain ⟨j, z, rfl⟩ := hy
        have h : ¬ ∃ t, x = put (d j) t := fun ⟨t, ht⟩ => hx ⟨j, t, ht⟩
        rw [pack_in hd]
        exact (earlier_replace (x := z) h _).2.mp hxy
      · rwa [pack_out hy]

/-- A signed request either returns a constant, or prefixes the result of one
forward or inverse invocation. The direction and argument are independent of f. -/
structure Target (T : Pair → Pair) : Prop where
  valid : ∀ f, Valid f → Valid (T f)
  call : ∀ b x, (∃ y, ∀ f, T f b x = y) ∨
    ∃ (s : Bool) (v : Word) (z : X), ∀ f, T f b x = put v (f s z)

theorem Target.nonexpanding {T : Pair → Pair} (h : Target T)
    {n : ℕ} {f g : Pair} (hfg : Near n f g) : Near n (T f) (T g) := by
  intro b x
  rcases h.call b x with ⟨y, hy⟩ | ⟨s, v, z, hz⟩
  · rw [hy, hy]
    exact fun _ _ => rfl
  · rw [hz, hz]
    exact ((hfg s z).put_left v).weaken (Nat.le_add_right _ _)

theorem const_target {f : Pair} (hf : Valid f) : Target (fun _ => f) :=
  ⟨fun _ _ => hf, fun b x => Or.inl ⟨f b x, fun _ => rfl⟩⟩

noncomputable def store (d : ι → Word) (T : ι → Pair → Pair) (f : Pair) : Pair :=
  pack d (fun i => T i f)

theorem store_target {d : ι → Word} (hd : Sep d) {T : ι → Pair → Pair}
    (hT : ∀ i, Target (T i)) : Target (store d T) := by
  classical
  refine ⟨fun f hf => pack_valid hd (fun i => (hT i).valid f hf), ?_⟩
  intro b x
  by_cases h : Hit d x
  · obtain ⟨i, x, rfl⟩ := h
    rcases (hT i).call b x with ⟨y, hy⟩ | ⟨s, v, z, hz⟩
    · exact Or.inl ⟨put (d i) y, fun f => by rw [store, pack_in hd, hy]⟩
    · exact Or.inr ⟨s, d i ++ v, z, fun f => by rw [store, pack_in hd, hz, put_append]⟩
  · exact Or.inl ⟨x, fun _ => pack_out h _ _⟩

theorem store_shrinks {d : ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) : Shrinks (store d T) := by
  classical
  intro n f g hfg b x
  by_cases h : Hit d x
  · obtain ⟨i, x, rfl⟩ := h
    rw [store, store, pack_in hd, pack_in hd]
    exact ((((hT i).nonexpanding hfg) b x).put_left (d i)).weaken
      (Nat.add_le_add_left (hl i) n)
  · rw [store, store, pack_out h, pack_out h]
    exact fun _ _ => rfl

def Prescribed (d : ι → Word) (T : ι → Pair → Pair) (f : Pair) : Prop :=
  (∀ i b x, f b (put (d i) x) = put (d i) (T i f b x)) ∧
  (∀ x, ¬Hit d x → ∀ b, f b x = x)

theorem prescribed_iff {d : ι → Word} (hd : Sep d)
    {T : ι → Pair → Pair} {f : Pair} :
    Prescribed d T f ↔ store d T f = f := by
  classical
  constructor
  · intro h
    funext b x
    by_cases hx : Hit d x
    · obtain ⟨i, x, rfl⟩ := hx
      rw [store, pack_in hd, h.1]
    · rw [store, pack_out hx, h.2 x hx]
  · intro h
    constructor
    · intro i b x
      exact (congrArg (fun g : Pair => g b (put (d i) x)) h.symm).trans (pack_in hd _ _ _ _)
    · intro x hx b
      exact (congrArg (fun g : Pair => g b x) h.symm).trans (pack_out hx _ _)

/-- Simultaneous solution of the forward and inverse equations. Constant
targets include a fresh free parameter, and the index type need not be finite. -/
theorem insertion {d : ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) :
    ∃! f, Valid f ∧ Prescribed d T f := by
  have hc := store_shrinks hd hl hT
  refine ⟨limit (store d T), ⟨limit_valid hc (store_target hd hT).valid,
    (prescribed_iff hd).mpr (fixed hc)⟩, ?_⟩
  exact fun _ h => unique hc ((prescribed_iff hd).mp h.2)

/-! ## Signed cylinder requests and an extra free slot -/

def flip (s : Bool) (f : Pair) : Pair := fun b => f (if s then !b else b)

theorem Valid.flip {f : Pair} (h : Valid f) (s : Bool) : Valid (flip s f) := by
  constructor
  · intro b x
    cases s <;> cases b
    · exact h.undo false x
    · exact h.undo true x
    · exact h.undo true x
    · exact h.undo false x
  · exact fun _ => h.cont _
  · exact fun _ => h.inc _

def compose (g f : Pair) : Pair
  | false => fun x => g false (f false x)
  | true => fun x => f true (g true x)

theorem Valid.compose {f g : Pair} (hg : Valid g) (hf : Valid f) : Valid (compose g f) := by
  constructor
  · rintro (_ | _) x
    · change f true (g true (g false (f false x))) = x
      rw [show g true (g false (f false x)) = f false x from hg.undo false _]
      exact hf.undo false x
    · change g false (f false (f true (g true x))) = x
      rw [show f false (f true (g true x)) = g true x from hf.undo true _]
      exact hg.undo true x
  · rintro (_ | _) x n
    · obtain ⟨m, hm⟩ := hg.cont false (f false x) n
      obtain ⟨k, hk⟩ := hf.cont false x m
      exact ⟨k, fun y hy => hm _ (hk y hy)⟩
    · obtain ⟨m, hm⟩ := hf.cont true (g true x) n
      obtain ⟨k, hk⟩ := hg.cont true x m
      exact ⟨k, fun y hy => hm _ (hk y hy)⟩
  · rintro (_ | _) x y h
    · exact hg.inc false _ _ (hf.inc false x y h)
    · exact hf.inc true _ _ (hg.inc true x y h)

/-- An increasing template B takes input cylinders uᵢ to output cylinders vᵢ.
On each one we independently choose a forward or inverse tail call. -/
noncomputable def requests (B : Pair) (u : ι → Word) (s : ι → Bool) (f : Pair) : Pair :=
  compose B (pack u (fun i => flip (s i) f))

theorem requests_target {B : Pair} (hB : Valid B) {u v : ι → Word} (hu : Sep u)
    (hv : ∀ i x, B false (put (u i) x) = put (v i) x) (s : ι → Bool) :
    Target (requests B u s) := by
  classical
  refine ⟨fun _ hf => hB.compose (pack_valid hu (fun i => hf.flip (s i))), ?_⟩
  rintro (_ | _) x
  · by_cases h : Hit u x
    · obtain ⟨i, x, rfl⟩ := h
      refine Or.inr ⟨if s i then true else false, v i, x, fun f => ?_⟩
      simp only [requests, compose, pack_in hu, hv, flip, Bool.not_false]
    · exact Or.inl ⟨B false x, fun f => by simp only [requests, compose, pack_out h]⟩
  · by_cases h : Hit u (B true x)
    · obtain ⟨i, y, hy⟩ := h
      refine Or.inr ⟨if s i then false else true, u i, y, fun f => ?_⟩
      simp only [requests, compose, hy, pack_in hu, flip, Bool.not_true]
    · exact Or.inl ⟨B true x, fun f => by simp only [requests, compose, pack_out h]⟩

def entries (T : ι → Pair → Pair) (q : Pair) : Option ι → Pair → Pair
  | none => fun _ => q
  | some i => T i

noncomputable def solve (d : Option ι → Word) (T : ι → Pair → Pair) (q : Pair) : Pair :=
  limit (store d (entries T q))

/-- Shrinking needs no assumption at all about the free parameter q. -/
theorem solve_spec {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) (q : Pair) :
    Prescribed d (entries T q) (solve d T q) := by
  classical
  apply (prescribed_iff hd).mpr
  apply fixed
  intro n f g hfg b x
  by_cases h : Hit d x
  · obtain ⟨i, x, rfl⟩ := h
    rw [store, store, pack_in hd, pack_in hd]
    cases i with
    | none => exact fun _ _ => rfl
    | some i =>
      exact ((((hT i).nonexpanding hfg) b x).put_left (d (some i))).weaken
        (Nat.add_le_add_left (hl (some i)) n)
  · rw [store, store, pack_out h, pack_out h]
    exact fun _ _ => rfl

/-- A dependence on the free parameter at bit depth n reaches a free call
within n recursive steps. A path which never reaches such a call is constant. -/
theorem solve_reaches {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) (q r : Pair) (n : ℕ) (b : Bool) (x : X)
    (h : ¬Agree n (solve d T q b x) (solve d T r b x)) :
    ∃ (s : Bool) (v : Word) (z : X), ∀ t, solve d T t b x = put v (t s z) := by
  classical
  have hs := solve_spec hd hl hT
  induction n generalizing b x with
  | zero => exact (h (fun j hj => (Nat.not_lt_zero j hj).elim)).elim
  | succ n ih =>
    by_cases hx : Hit d x
    · obtain ⟨i, y, rfl⟩ := hx
      cases i with
      | none => exact ⟨b, d none, y, fun t => (hs t).1 none b y⟩
      | some i =>
        have he (t : Pair) : solve d T t b (put (d (some i)) y) =
            put (d (some i)) (T i (solve d T t) b y) := (hs t).1 (some i) b y
        rw [he, he] at h
        rcases (hT i).call b y with ⟨z, hz⟩ | ⟨c, w, z, hz⟩
        · rw [hz, hz] at h
          exact (h (fun _ _ => rfl)).elim
        · rw [hz, hz] at h
          have h' : ¬Agree n (solve d T q c z) (solve d T r c z) := by
            intro ha
            have hp := hl (some i)
            exact h (((ha.put_left w).put_left (d (some i))).weaken (by omega))
          obtain ⟨s, v, a, hv⟩ := ih c z h'
          exact ⟨s, d (some i) ++ (w ++ v), a, fun t => by rw [he, hz, hv, put_append, put_append]⟩
    · rw [(hs q).2 x hx b, (hs r).2 x hx b] at h
      exact (h (fun _ _ => rfl)).elim

theorem solve_target {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Target (T i)) : Target (solve d T) := by
  classical
  constructor
  · intro q hq
    have hv : ∀ i, Target (entries T q i) := by
      rintro (_ | i)
      · exact const_target hq
      · exact hT i
    exact limit_valid (store_shrinks hd hl hv) (store_target hd hv).valid
  · intro b x
    by_cases h : ∀ q, solve d T q b x = solve d T blank b x
    · exact Or.inl ⟨_, h⟩
    · push Not at h
      obtain ⟨q, hq⟩ := h
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
      exact Or.inr (solve_reaches hd hl hT q blank (j+1) b x
        (fun he => hj (he j (Nat.lt_succ_self _))))

/-! ## Uniform calls and dense prefix patches -/

/-- A call uses a single pair of input and output prefixes on a whole cylinder. -/
def Calls (T : Pair → Pair) : Prop :=
  ∀ b x, (∃ y, ∀ f, T f b x = y) ∨
    ∃ (s : Bool) (u v : Word) (z : X), x = put u z ∧
      ∀ f y, T f b (put u y) = put v (f s y)

/-- Inside the specified cylinder there is a subcylinder mapped by a prefix replacement. -/
def Patch (f : Pair) (b : Bool) (p : Word) : Prop :=
  ∃ w v : Word, ∀ x, f b (put (p ++ w) x) = put v x

def Patches (f : Pair) : Prop := ∀ b p, Patch f b p

structure Family (T : Pair → Pair) : Prop where
  valid : ∀ f, Valid f → Valid (T f)
  calls : Calls T
  patches : Patches (T blank)

theorem Family.target {T : Pair → Pair} (h : Family T) : Target T := by
  refine ⟨h.valid, fun b x => ?_⟩
  rcases h.calls b x with h | ⟨s, u, v, z, rfl, hz⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, v, z, fun f => hz f z⟩

theorem blank_patches : Patches blank :=
  fun _ p => ⟨[], p, fun _ => by simp only [List.append_nil, blank]⟩

theorem const_family {f : Pair} (hf : Valid f) (hp : Patches f) : Family (fun _ => f) :=
  ⟨fun _ _ => hf, fun b x => Or.inl ⟨f b x, fun _ => rfl⟩, hp⟩

theorem comparable {u v : Word} {x y : X} (h : put u x = put v y) :
    (∃ r, u = v ++ r) ∨ (∃ r, v = u ++ r) := by
  induction u generalizing v with
  | nil => exact Or.inr ⟨v, rfl⟩
  | cons a u ih =>
    cases v with
    | nil => exact Or.inl ⟨a :: u, rfl⟩
    | cons b v =>
      have hab : a = b := congrFun h 0
      subst b
      have ht : put u x = put v y := funext fun k => congrFun h (k+1)
      rcases ih ht with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg (List.cons a) hr⟩
      · exact Or.inr ⟨r, congrArg (List.cons a) hr⟩

theorem put_ext {u v : Word} (h : ∀ x, put u x = put v x) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons a v =>
      have hn : (!a) = a := congrFun (h (fun _ => !a)) 0
      cases a <;> cases hn
  | cons a u ih =>
    cases v with
    | nil =>
      have hn : a = (!a) := congrFun (h (fun _ => !a)) 0
      cases a <;> cases hn
    | cons b v =>
      have hab : a = b := congrFun (h (fun _ => false)) 0
      have huv := ih (v := v) (fun x => funext fun n => congrFun (h x) (n+1))
      rw [hab, huv]

def Request (T : Pair → Pair) (b c : Bool) (u v : Word) : Prop :=
  ∀ f z, T f b (put u z) = put v (f c z)

/-- The actual request codes are prefix-free. At an intersection even the sign
and output code are forced, since the parameter may be tested on arbitrary pairs. -/
theorem Request.disjoint {T : Pair → Pair} {b c c' : Bool} {u u' v v' : Word} {x y : X}
    (h : Request T b c u v) (k : Request T b c' u' v') (he : put u x = put u' y) :
    u = u' ∧ c = c' ∧ v = v' := by
  have eq (f : Pair) (z t : X) (hz : put u z = put u' t) : put v (f c z) = put v' (f c' t) :=
    (h f z).symm.trans ((congrArg (T f b) hz).trans (k f t))
  have hv : v = v' := put_ext fun a => eq (fun _ _ => a) x y he
  subst v'
  have hc : c = c' := congrFun (put_inj _ (eq (fun a _ _ => a) x y he)) 0
  have ht (z t : X) (hz : put u z = put u' t) : z = t := put_inj _ (eq blank z t hz)
  refine ⟨?_, hc, rfl⟩
  rcases comparable he with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hnil : [] = r := put_ext fun z => ht z (put r z) (by rw [hr, put_append])
    rw [hr, ← hnil, List.append_nil]
  · have hnil : r = [] := put_ext fun z => ht (put r z) z (by rw [hr, put_append])
    rw [hr, hnil, List.append_nil]

theorem patch_via {f g : Pair} {b c : Bool} {p u v : Word} {x y : X}
    (he : put p x = put u y)
    (hc : ∀ t, f b (put u t) = put v (g c t))
    (hg : ∀ r : Word, r = [] ∨ p = u ++ r → Patch g c r) :
    Patch f b p := by
  rcases comparable he with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨w, a, hw⟩ := hg r (Or.inr hr)
    refine ⟨w, v ++ a, fun t => ?_⟩
    rw [hr, List.append_assoc, put_append, hc, hw, put_append]
  · obtain ⟨w, a, hw⟩ := hg [] (Or.inl rfl)
    refine ⟨r ++ w, v ++ a, fun t => ?_⟩
    simp only [List.nil_append] at hw
    rw [← List.append_assoc, ← hr, put_append, hc, hw, put_append]

theorem pack_patch {d : ι → Word} (hd : Sep d) {F : ι → Pair} (b : Bool) (p : Word)
    (hF : ∀ i r, r = [] ∨ p = d i ++ r → Patch (F i) b r) :
    Patch (pack d F) b p := by
  classical
  by_cases h : ∃ x, Hit d (put p x)
  · obtain ⟨x, i, y, he⟩ := h
    exact patch_via he (pack_in hd F b i) (hF i)
  · refine ⟨[], p, fun x => ?_⟩
    rw [List.append_nil, pack_out (fun ht => h ⟨x, ht⟩)]

theorem pack_patches {d : ι → Word} (hd : Sep d) {F : ι → Pair}
    (hF : ∀ i, Patches (F i)) : Patches (pack d F) :=
  fun b p => pack_patch hd b p (fun i r _ => hF i b r)

theorem Family.patch {T : Pair → Pair} (h : Family T) {f : Pair} (b : Bool) (p : Word)
    (hf : ∀ c (r : Word), r.length ≤ p.length → Patch f c r) : Patch (T f) b p := by
  classical
  by_cases he : ∀ x, T f b (put p x) = T blank b (put p x)
  · obtain ⟨w, v, hw⟩ := h.patches b p
    refine ⟨w, v, fun x => ?_⟩
    rw [put_append, he, ← put_append, hw]
  · push Not at he
    obtain ⟨x, hx⟩ := he
    rcases h.calls b (put p x) with ⟨y, hy⟩ | ⟨s, u, v, y, hy, hc⟩
    · exact (hx ((hy _).trans (hy _).symm)).elim
    · apply patch_via hy (hc f)
      intro r hr
      apply hf
      rcases hr with rfl | rfl <;> simp

theorem Family.preserve {T : Pair → Pair} (h : Family T) {f : Pair} (hf : Patches f) :
    Patches (T f) := fun b p => h.patch b p (fun c r _ => hf c r)

/-- Substitution of a new single-call family into a previous family. -/
theorem Family.substitute {T U : Pair → Pair} (h : Family T) (k : Family U) :
    Family (fun f => T (U f)) := by
  refine ⟨fun f hf => h.valid _ (k.valid f hf), ?_, h.preserve k.patches⟩
  intro b x
  rcases h.calls b x with ⟨y, hy⟩ | ⟨s, u, v, z, rfl, hz⟩
  · exact Or.inl ⟨y, fun f => hy (U f)⟩
  · rcases k.calls s z with ⟨y, hy⟩ | ⟨c, w, a, t, rfl, ht⟩
    · exact Or.inl ⟨put v y, fun f => by simp only [hz, hy]⟩
    · exact Or.inr ⟨c, u ++ w, v ++ a, t, (put_append _ _ _).symm,
        fun f y => by simp only [put_append, hz, ht]⟩

theorem store_family {d : ι → Word} (hd : Sep d) {T : ι → Pair → Pair}
    (hT : ∀ i, Family (T i)) : Family (store d T) := by
  classical
  refine ⟨(store_target hd (fun i => (hT i).target)).valid, ?_,
    pack_patches hd (fun i => (hT i).patches)⟩
  intro b x
  by_cases h : Hit d x
  · obtain ⟨i, x, rfl⟩ := h
    rcases (hT i).calls b x with ⟨y, hy⟩ | ⟨s, u, v, z, rfl, hz⟩
    · exact Or.inl ⟨put (d i) y, fun f => by rw [store, pack_in hd, hy]⟩
    · exact Or.inr ⟨s, d i ++ u, d i ++ v, z, (put_append _ _ _).symm,
        fun f y => by rw [put_append, store, pack_in hd, hz, put_append]⟩
  · exact Or.inl ⟨x, fun _ => pack_out h _ _⟩

theorem requests_family {B : Pair} (hB : Valid B) (hp : Patches B)
    {u v : ι → Word} (hu : Sep u)
    (hv : ∀ i x, B false (put (u i) x) = put (v i) x) (s : ι → Bool) :
    Family (requests B u s) := by
  classical
  refine ⟨(requests_target hB hu hv s).valid, ?_, ?_⟩
  · rintro (_ | _) x
    · by_cases h : Hit u x
      · obtain ⟨i, x, rfl⟩ := h
        refine Or.inr ⟨if s i then true else false, u i, v i, x, rfl, fun f y => ?_⟩
        simp only [requests, compose, pack_in hu, hv, flip, Bool.not_false]
      · exact Or.inl ⟨B false x, fun f => by simp only [requests, compose, pack_out h]⟩
    · by_cases h : Hit u (B true x)
      · obtain ⟨i, y, hy⟩ := h
        have inv (z : X) : B true (put (v i) z) = put (u i) z := by
          rw [← hv]
          exact hB.undo false _
        have hx : x = put (v i) y := by
          rw [← hv, ← hy]
          exact (hB.undo true _).symm
        refine Or.inr ⟨if s i then false else true, v i, u i, y, hx, fun f t => ?_⟩
        simp only [requests, compose, inv, pack_in hu, flip, Bool.not_true]
      · exact Or.inl ⟨B true x, fun f => by simp only [requests, compose, pack_out h]⟩
  · have e : pack u (fun i => flip (s i) blank) = blank := by
      funext b x
      by_cases h : Hit u x
      · obtain ⟨i, x, rfl⟩ := h
        rw [pack_in hu]
        rfl
      · exact pack_out h _ _
    have eb : requests B u s blank = B := by
      rw [requests, e]
      funext b x
      cases b <;> rfl
    rwa [eb]

theorem solve_calls {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) : Calls (solve d T) := by
  classical
  have hs := solve_spec hd hl (fun i => (hT i).target)
  have aux (n : ℕ) (b : Bool) (x : X) (q : Pair)
      (h : ¬Agree n (solve d T q b x) (solve d T blank b x)) :
      ∃ (s : Bool) (u v : Word) (z : X), x = put u z ∧
        ∀ f y, solve d T f b (put u y) = put v (f s y) := by
    induction n generalizing b x with
    | zero => exact (h (fun j hj => (Nat.not_lt_zero j hj).elim)).elim
    | succ n ih =>
      by_cases hx : Hit d x
      · obtain ⟨i, y, rfl⟩ := hx
        cases i with
        | none =>
          exact ⟨b, d none, d none, y, rfl, fun t z => (hs t).1 none b z⟩
        | some i =>
          have he (t : Pair) (z : X) : solve d T t b (put (d (some i)) z) =
              put (d (some i)) (T i (solve d T t) b z) := (hs t).1 (some i) b z
          rw [he, he] at h
          rcases (hT i).calls b y with ⟨z, hz⟩ | ⟨c, l, r, z, rfl, hz⟩
          · rw [hz, hz] at h
            exact (h (fun _ _ => rfl)).elim
          · rw [hz, hz] at h
            have h' : ¬Agree n (solve d T q c z) (solve d T blank c z) := by
              intro ha
              have hp := hl (some i)
              exact h (((ha.put_left r).put_left (d (some i))).weaken (by omega))
            obtain ⟨s, u, v, a, rfl, hv⟩ := ih c z h'
            refine ⟨s, d (some i) ++ (l ++ u), d (some i) ++ (r ++ v), a, ?_, ?_⟩
            · rw [put_append, put_append]
            · intro t w
              rw [put_append, put_append, he, hz, hv, put_append, put_append]
      · rw [(hs q).2 x hx b, (hs blank).2 x hx b] at h
        exact (h (fun _ _ => rfl)).elim
  intro b x
  by_cases h : ∀ q, solve d T q b x = solve d T blank b x
  · exact Or.inl ⟨_, h⟩
  · push Not at h
    obtain ⟨q, hq⟩ := h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
    exact Or.inr (aux (j+1) b x q (fun he => hj (he j (Nat.lt_succ_self _))))

/-- A restriction to n bits can force at most n recursive entries. When the
restriction is exhausted, the free slot provides a known patch in either direction. -/
theorem solve_patches {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) {q : Pair} (hq : Patches q) :
    Patches (solve d T q) := by
  have hs := solve_spec hd hl (fun i => (hT i).target) q
  have h0 (b : Bool) : Patch (solve d T q) b [] := by
    obtain ⟨w, v, hw⟩ := hq b []
    simp only [List.nil_append] at hw
    refine ⟨d none ++ w, d none ++ v, fun x => ?_⟩
    rw [List.nil_append, put_append, hs.1]
    change put (d none) (q b (put w x)) = _
    rw [hw, put_append]
  have aux (n : ℕ) (b : Bool) (p : Word) (hp : p.length ≤ n) :
      Patch (solve d T q) b p := by
    induction n generalizing b p with
    | zero =>
      have he : p = [] := List.length_eq_zero_iff.mp (by omega)
      rw [he]
      exact h0 b
    | succ n ih =>
      rw [← (prescribed_iff hd).mp hs, store]
      apply pack_patch hd
      intro i r hr
      cases i with
      | none => exact hq b r
      | some i =>
        refine (hT i).patch (f := solve d T q) b r ?_
        intro c w hw
        apply ih c w
        have hh := hl (some i)
        rcases hr with rfl | rfl
        · simp only [List.length_nil] at hw
          omega
        · rw [List.length_append] at hp
          omega
  exact fun b p => aux p.length b p le_rfl

theorem solve_family {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) : Family (solve d T) :=
  ⟨(solve_target hd hl (fun i => (hT i).target)).valid, solve_calls hd hl hT,
    solve_patches hd hl hT blank_patches⟩

/-! ## Shift cancellation and extraction in arbitrary ambient permutations -/

section Extraction

variable {α β γ : Type*}

def comm (P S : Equiv.Perm α) : Equiv.Perm α := P * S * P⁻¹ * S⁻¹

theorem comm_eval (P S : Equiv.Perm α) (x : α) :
    comm P S (S (P x)) = P (S x) := by
  change P (S (P.symm (S.symm (S (P x))))) = _
  rw [S.symm_apply_apply, P.symm_apply_apply]

def OnBox (P : Equiv.Perm α) (i : β → α) (f : Equiv.Perm β) : Prop :=
  (∀ x, P (i x) = i (f x)) ∧ (∀ y, (¬ ∃ x, y = i x) → P y = y)

/-- The entire positive half of the shift orbit carries identical copies of h.
Only the first copy survives the commutator. -/
theorem stack_cancel (z : ℕ → β → α) (P S : Equiv.Perm α) (h : Equiv.Perm β)
    (sep : ∀ n x y, z 0 x ≠ z (n+1) y)
    (shift : ∀ n x, S (z n x) = z (n+1) x)
    (copies : ∀ n x, P (z n x) = z n (h x))
    (outside : ∀ a, (¬ ∃ n x, a = z n x) → P a = a) :
    OnBox (comm P S) (z 0) h := by
  classical
  constructor
  · intro x
    have hh : P (S.symm (z 0 x)) = S.symm (z 0 x) := by
      apply outside
      rintro ⟨n, y, hy⟩
      have e := congrArg S hy
      rw [S.apply_symm_apply, shift] at e
      exact sep n x y e
    have e := comm_eval P S (S.symm (z 0 x))
    rwa [hh, S.apply_symm_apply, copies] at e
  · intro a ha
    obtain ⟨y, rfl⟩ := S.surjective a
    obtain ⟨x, rfl⟩ := P.surjective y
    rw [comm_eval]
    by_cases hx : ∃ n t, x = z n t
    · obtain ⟨n, t, rfl⟩ := hx
      rw [shift, copies, copies, shift]
    · have he := outside x hx
      rw [he] at ha ⊢
      apply outside
      rintro ⟨_ | n, t, ht⟩
      · exact ha ⟨t, ht⟩
      · rw [← shift] at ht
        exact hx ⟨n, t, S.injective ht⟩

/-- No restriction on the ambient A outside i is needed. -/
theorem transport (i j : β → α) (A R L : Equiv.Perm α)
    (P S : Equiv.Perm β) (hA : ∀ x, A (i x) = j (P x))
    (hR : OnBox R i S) (hL : OnBox L j S) :
    OnBox (A * R * A⁻¹ * L⁻¹) j (comm P S) := by
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := S.surjective x
    obtain ⟨t, rfl⟩ := P.surjective y
    change A (R (A.symm (L.symm (j (S (P t)))))) = _
    rw [← hL.1, L.symm_apply_apply, ← hA, A.symm_apply_apply, hR.1, hA, comm_eval]
  · intro a ha
    have hl : L.symm a = a := by
      exact L.injective ((L.apply_symm_apply _).trans (hL.2 _ ha).symm)
    have hr : R (A.symm a) = A.symm a := by
      apply hR.2
      rintro ⟨x, hx⟩
      have ht := congrArg A hx
      rw [A.apply_symm_apply, hA] at ht
      exact ha ⟨P x, ht⟩
    change A (R (A.symm (L.symm a))) = _
    rw [hl, hr, A.apply_symm_apply]

theorem OnBox.comp {P : Equiv.Perm α} {Q : Equiv.Perm β} {R : Equiv.Perm γ}
    {i : β → α} {j : γ → β} (hp : OnBox P i Q) (hq : OnBox Q j R) :
    OnBox P (i ∘ j) R := by
  classical
  constructor
  · intro x
    simp only [Function.comp_apply, hp.1, hq.1]
  · intro x hx
    by_cases h : ∃ y, x = i y
    · obtain ⟨y, rfl⟩ := h
      have hn : ¬∃ a, y = j a := by
        rintro ⟨a, rfl⟩
        exact hx ⟨a, rfl⟩
      rw [hp.1, hq.2 y hn]
    · exact hp.2 _ h

theorem OnBox.conjugate {P : Equiv.Perm α} {Q : Equiv.Perm β} {i : β → α}
    (hp : OnBox P i Q) (B : Equiv.Perm α) : OnBox (B * P * B⁻¹) (B ∘ i) Q := by
  constructor
  · intro x
    change B (P (B.symm (B (i x)))) = B (i (Q x))
    rw [B.symm_apply_apply, hp.1]
  · intro a ha
    have hn : ¬ ∃ x, B.symm a = i x := by
      rintro ⟨x, hx⟩
      exact ha ⟨x, (B.apply_symm_apply a).symm.trans (congrArg B hx)⟩
    change B (P (B.symm a)) = _
    rw [hp.2 _ hn, B.apply_symm_apply]

end Extraction

/-- Forward permutation of a valid pair. -/
def perm {f : Pair} (hf : Valid f) : Equiv.Perm X where
  toFun := f false
  invFun := f true
  left_inv := hf.undo false
  right_inv := hf.undo true

def addresses : ℕ → Word
  | 0 => [true, false]
  | n+1 => true :: addresses n

theorem begins (n : ℕ) (x : X) : put (addresses n) x 0 = true := by
  cases n <;> rfl

theorem addresses_sep : Sep addresses := by
  intro n
  induction n with
  | zero =>
    rintro (_ | j) x y h
    · rfl
    · have h1 : false = put (addresses j) y 0 := congrFun h 1
      rw [begins] at h1
      contradiction
  | succ n ih =>
    rintro (_ | j) x y h
    · have h1 : put (addresses n) x 0 = false := congrFun h 1
      rw [begins] at h1
      contradiction
    · exact congrArg Nat.succ (ih j x y (funext (fun k => congrFun h (k+1))))

noncomputable def stack (h : Pair) : Pair := pack addresses (fun _ => h)

theorem stack_valid {h : Pair} (hh : Valid h) : Valid (stack h) :=
  pack_valid addresses_sep (fun _ => hh)

theorem stack_target {T : Pair → Pair} (hT : Target T) :
    Target (fun f => stack (T f)) :=
  store_target (T := fun _ => T) addresses_sep (fun _ => hT)

theorem stack_family {T : Pair → Pair} (hT : Family T) :
    Family (fun f => stack (T f)) :=
  store_family (T := fun _ => T) addresses_sep (fun _ => hT)

theorem extract {h : Pair} (hh : Valid h) (S : Equiv.Perm X)
    (shift : ∀ n x, S (put (addresses n) x) = put (addresses (n+1)) x) :
    OnBox (comm (perm (stack_valid hh)) S) (put (addresses 0)) (perm hh) := by
  refine stack_cancel (fun n => put (addresses n)) _ _ _ ?_ shift ?_ ?_
  · intro n x y he
    exact Nat.zero_ne_add_one n (addresses_sep _ _ _ _ he)
  · exact fun n x => pack_in addresses_sep (fun _ => h) false n x
  · exact fun _ hx => pack_out hx (fun _ => h) false

/-! ## One explicit shift on binary sequences -/

/-- The shift 00 → 0, 01 → 10, 1 → 11, together with its inverse. -/
def binaryShift : Pair
  | false => fun x =>
    if x 0 then cons true x
    else if x 1 then cons true (cons false (tail (tail x)))
    else tail x
  | true => fun x =>
    if x 0 then
      if x 1 then tail x else cons false (cons true (tail (tail x)))
    else cons false x

def chart : Bool → Option Bool → Word
  | false, none => [false, false]
  | false, some false => [false, true]
  | false, some true => [true]
  | true, none => [false]
  | true, some false => [true, false]
  | true, some true => [true, true]

theorem chart_cover (b : Bool) (x : X) : ∃ i y, x = put (chart b i) y := by
  obtain ⟨a, c, y, rfl⟩ : ∃ a c y, x = cons a (cons c y) :=
    ⟨x 0, tail x 0, tail (tail x), by rw [eta, eta]⟩
  cases b <;> cases a <;> cases c
  · exact ⟨none, y, rfl⟩
  · exact ⟨some false, y, rfl⟩
  · exact ⟨some true, cons false y, rfl⟩
  · exact ⟨some true, cons true y, rfl⟩
  · exact ⟨none, cons false y, rfl⟩
  · exact ⟨none, cons true y, rfl⟩
  · exact ⟨some false, y, rfl⟩
  · exact ⟨some true, y, rfl⟩

theorem shift_chart (b : Bool) (i : Option Bool) (x : X) :
    binaryShift b (put (chart b i) x) = put (chart (!b) i) x := by
  cases b <;> rcases i with _ | (_ | _) <;> rfl

theorem binaryShift_valid : Valid binaryShift := by
  constructor
  · intro b x
    obtain ⟨i, x, rfl⟩ := chart_cover b x
    rw [shift_chart, shift_chart, Bool.not_not]
  · intro b x n
    obtain ⟨i, x, rfl⟩ := chart_cover b x
    refine ⟨n + (chart b i).length, fun y hy => ?_⟩
    obtain ⟨z, rfl, hz⟩ := same_head hy
    rw [shift_chart, shift_chart]
    exact (hz.put_left _).weaken (Nat.le_add_right _ _)
  · intro b x y h
    obtain ⟨i, x, rfl⟩ := chart_cover b x
    obtain ⟨j, y, rfl⟩ := chart_cover b y
    rw [shift_chart, shift_chart]
    cases b <;> rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;>
      simp [chart, put, earlier_cons] at h ⊢ <;> exact h

def S : Equiv.Perm X := perm binaryShift_valid

theorem S_step (n : ℕ) (x : X) : S (put (addresses n) x) = put (addresses (n+1)) x := by
  cases n <;> rfl

theorem extract_stack {h : Pair} (hh : Valid h) :
    OnBox (comm (perm (stack_valid hh)) S) (put [true, false]) (perm hh) :=
  extract hh S S_step

/-- Extraction using a single occurrence of a box in the ambient map A,
irrespective of A's behavior elsewhere. -/
theorem extract_in_box {α : Type*} {h : Pair} (hh : Valid h) (i j : X → α)
    (A R L : Equiv.Perm α) (hA : ∀ x, A (i x) = j (stack h false x))
    (hR : OnBox R i S) (hL : OnBox L j S) :
    OnBox (A * R * A⁻¹ * L⁻¹) (j ∘ put [true, false]) (perm hh) :=
  (transport i j A R L (perm (stack_valid hh)) S hA hR hL).comp (extract_stack hh)

/-! ## Simultaneous extraction and the distinguished free slot -/

def parallel {α : Type*} (P : ι → Equiv.Perm α) : Equiv.Perm (ι × α) where
  toFun x := (x.1, P x.1 x.2)
  invFun x := (x.1, (P x.1).symm x.2)
  left_inv := by rintro ⟨t, x⟩; simp
  right_inv := by rintro ⟨t, x⟩; simp

theorem parallel_box {α β : Type*} {P : ι → Equiv.Perm α} {Q : ι → Equiv.Perm β}
    {i : β → α} (h : ∀ t, OnBox (P t) i (Q t)) :
    OnBox (parallel P) (fun x : ι × β => (x.1, i x.2)) (parallel Q) := by
  constructor
  · rintro ⟨t, x⟩
    exact congrArg (Prod.mk t) ((h t).1 x)
  · rintro ⟨t, x⟩ hx
    have hm : ¬ ∃ y, x = i y := by
      rintro ⟨y, rfl⟩
      exact hx ⟨(t, y), rfl⟩
    exact congrArg (Prod.mk t) ((h t).2 x hm)

/-- Different occurrences may carry completely different maps. -/
theorem extract_many {α : Type*} {h : ι → Pair} (hh : ∀ t, Valid (h t))
    (i j : ι × X → α) (A R L : Equiv.Perm α)
    (hA : ∀ t x, A (i (t, x)) = j (t, stack (h t) false x))
    (hR : OnBox R i (parallel (fun _ => S))) (hL : OnBox L j (parallel (fun _ => S))) :
    OnBox (A * R * A⁻¹ * L⁻¹) (fun x : ι × X => j (x.1, put [true, false] x.2))
      (parallel (fun t => perm (hh t))) := by
  have a := transport i j A R L (parallel (fun t => perm (stack_valid (hh t))))
    (parallel (fun _ => S)) (fun x => hA x.1 x.2) hR hL
  exact a.comp (parallel_box (fun t => extract_stack (hh t)))

noncomputable def program (d : Option ι → Word) (T : ι → Pair → Pair) : Pair → Pair :=
  solve d (fun i f => stack (T i f))

theorem program_family {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) : Family (program d T) :=
  solve_family hd hl (fun i => stack_family (hT i))

theorem program_free {d : Option ι → Word} (hd : Sep d) (hl : ∀ i, 0 < (d i).length)
    {T : ι → Pair → Pair} (hT : ∀ i, Family (T i)) (q : Pair) (b : Bool) (x : X) :
    program d T q b (put (d none) x) = put (d none) (q b x) :=
  (solve_spec hd hl (fun i => (stack_family (hT i)).target) q).1 none b x

/-- Read one recursively specified entry of the program, for every free parameter. -/
theorem program_read {α : Type*} {d : Option ι → Word} (hd : Sep d)
    (hl : ∀ i, 0 < (d i).length) {T : ι → Pair → Pair} (hT : ∀ i, Family (T i))
    {q : Pair} (hq : Valid q) (t : ι) (i j : X → α) (A R L : Equiv.Perm α)
    (hA : ∀ x, A (i x) = j (program d T q false x))
    (hR : OnBox R (i ∘ put (d (some t))) S) (hL : OnBox L (j ∘ put (d (some t))) S) :
    OnBox (A * R * A⁻¹ * L⁻¹) ((j ∘ put (d (some t))) ∘ put [true, false])
      (perm ((hT t).valid _ ((program_family hd hl hT).valid q hq))) := by
  refine extract_in_box ((hT t).valid _ ((program_family hd hl hT).valid q hq))
    _ _ A R L ?_ hR hL
  intro x
  have he : program d T q false (put (d (some t)) x) =
      put (d (some t)) (stack (T t (program d T q)) false x) :=
    (solve_spec hd hl (fun k => (stack_family (hT k)).target) q).1 (some t) false x
  simp only [Function.comp_apply, hA, he]

end K2179.Insert

#print axioms K2179.Insert.insertion
#print axioms K2179.Insert.requests_target
#print axioms K2179.Insert.solve_target
#print axioms K2179.Insert.requests_family
#print axioms K2179.Insert.solve_family
#print axioms K2179.Insert.Family.substitute
#print axioms K2179.Insert.Request.disjoint
#print axioms K2179.Insert.stack_family
#print axioms K2179.Insert.extract_in_box
#print axioms K2179.Insert.extract_many
#print axioms K2179.Insert.program_read
