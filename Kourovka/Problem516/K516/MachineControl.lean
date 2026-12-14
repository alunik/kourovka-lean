import K516.MachineBridge

/-!
Compile commands to finite control by taking a program location to be the
remaining list of commands. A loop body returns to the same control location.
-/

namespace K516.Counter
open Cmd Relation

private abbrev Loc := List Cmd

/-- Locations of a command, including its return location. -/
private def sites : Cmd → Loc → List Loc
  | skip, k => [skip::k,k]
  | inc i, k => [inc i::k,k]
  | seq a b, k => (seq a b::k)::(sites a (b::k) ++ sites b k)
  | loop i a, k => k::sites a (loop i a::k)

private theorem sites_ret (a : Cmd) (k : Loc) : k ∈ sites a k := by
  induction a generalizing k <;> simp [sites, *]

private theorem sites_head (a : Cmd) (k : Loc) : a::k ∈ sites a k := by
  cases a <;> simp [sites,sites_ret]

private def allowed (P : Loc → Prop) : Loc → Prop
  | [] => True
  | skip::k => P k
  | inc _::k => P k
  | seq a b::k => P (a::b::k)
  | loop i a::k => P k ∧ P (a::loop i a::k)

private theorem closed {P : Loc → Prop} (c : Cmd) (k : Loc)
    (h : ∀ x ∈ sites c k, P x) (hk : allowed P k) : ∀ x ∈ sites c k, allowed P x := by
  induction c generalizing k with
  | skip =>
    intro x hx
    simp [sites] at hx
    rcases hx with rfl|rfl
    · exact h _ (sites_ret ..)
    · exact hk
  | inc i =>
    intro x hx
    simp [sites] at hx
    rcases hx with rfl|rfl
    · exact h _ (sites_ret ..)
    · exact hk
  | seq a b ia ib =>
    have ha : ∀ x ∈ sites a (b::k), P x :=
      fun x hx => h x (by simp [sites,hx])
    have hb : ∀ x ∈ sites b k, P x := fun x hx => h x (by simp [sites,hx])
    have hb' := ib k hb hk
    intro x hx
    simp only [sites,List.mem_cons,List.mem_append] at hx
    rcases hx with rfl|hx|hx
    · exact ha _ (sites_head ..)
    · exact ia _ ha (hb' _ (sites_head ..)) x hx
    · exact hb' x hx
  | loop i a ih =>
    have ha : ∀ x ∈ sites a (loop i a::k), P x := fun x hx => h x (by simp [sites,hx])
    have hloop : allowed P (loop i a::k) := ⟨h _ (sites_ret ..),ha _ (sites_head ..)⟩
    intro x hx
    simp only [sites,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact hk
    · exact ih _ ha hloop x hx

private abbrev State (d : Cmd) := {k : Loc // k ∈ sites d []}

private noncomputable def atLoc (d : Cmd) (k : Loc) : State d := by
  classical
  exact if h : k ∈ sites d [] then ⟨k,h⟩ else ⟨[],sites_ret ..⟩

private theorem atLoc_val {d : Cmd} {k : Loc} (hk : k ∈ sites d []) : (atLoc d k).val = k := by
  simp [atLoc,hk]

private noncomputable def op (d : Cmd) : Loc → Op (State d)
  | [] => .halt
  | skip::k => .jump (atLoc d k)
  | inc i::k => .inc i (atLoc d k)
  | seq a b::k => .jump (atLoc d (a::b::k))
  | loop i a::k => .dec i (atLoc d k) (atLoc d (a::loop i a::k))

private noncomputable def assembly (d : Cmd) (x : State d) := op d x.val

private theorem emit {c : Cmd} {s t : Mem} (h : Runs c s t) (d : Cmd) (k : Loc)
    (hk : ∀ x ∈ sites c k, x ∈ sites d []) :
    ReflTransGen (step (assembly d)) (atLoc d (c::k),s) (atLoc d k,t) := by
  induction h generalizing k with
  | skip =>
    apply ReflTransGen.single
    simp only [step,assembly,atLoc_val (hk _ (sites_head ..)),op,Op.step]
  | inc =>
    apply ReflTransGen.single
    simp only [step,assembly,atLoc_val (hk _ (sites_head ..)),op,Op.step]
  | @seq s t u a b _ _ ia ib =>
    have ha := ia (b::k) (fun x hx => hk x (by simp [sites,hx]))
    have hb := ib k (fun x hx => hk x (by simp [sites,hx]))
    refine ReflTransGen.head ?_ (ha.trans hb)
    simp only [step,assembly,atLoc_val (hk _ (sites_head ..)),op,Op.step]
  | done hz =>
    apply ReflTransGen.single
    simp only [step,assembly,atLoc_val (hk _ (sites_head ..)),op,Op.step,hz,ite_true]
  | @more s t u i a hne _ _ ia ib =>
    have ha := ia (loop i a::k) (fun x hx => hk x (by simp [sites,hx]))
    refine ReflTransGen.head ?_ (ha.trans (ib k hk))
    simp only [step,assembly,atLoc_val (hk _ (sites_head ..)),op,Op.step,ite_eq_right hne]

private def finishes : Loc → Mem → Mem → Prop
  | [], s, u => s = u
  | c::k, s, u => ∃ t, Runs c s t ∧ finishes k t u

private theorem pull {d : Cmd} {k : Loc} (hk : allowed (fun x => x ∈ sites d []) k)
    {s u : Mem} {y : State d × Mem} (hs : (op d k).step s y)
    (hy : finishes y.1.val y.2 u) : finishes k s u := by
  cases k with
  | nil => exact False.elim hs
  | cons c k =>
    cases c with
    | skip =>
      change y = _ at hs
      subst y
      simp only [atLoc_val (show k ∈ sites d [] from hk)] at hy
      exact ⟨s,.skip,hy⟩
    | inc i =>
      change y = _ at hs
      subst y
      simp only [atLoc_val (show k ∈ sites d [] from hk)] at hy
      exact ⟨_,.inc,hy⟩
    | seq a b =>
      change y = _ at hs
      subst y
      simp only [atLoc_val (show a::b::k ∈ sites d [] from hk),finishes] at hy
      obtain ⟨t,ha,v,hb,ht⟩ := hy
      exact ⟨v,.seq ha hb,ht⟩
    | loop i a =>
      change k ∈ sites d [] ∧ a::loop i a::k ∈ sites d [] at hk
      simp only [op,Op.step] at hs
      by_cases hz : s i = 0
      · rw [ite_eq_left hz] at hs
        subst y
        simp only [atLoc_val hk.1] at hy
        exact ⟨s,.done hz,hy⟩
      · rw [ite_eq_right hz] at hs
        subst y
        simp only [atLoc_val hk.2,finishes] at hy
        obtain ⟨t,ha,v,hb,ht⟩ := hy
        exact ⟨v,.more hz ha hb,ht⟩

private theorem assembly_iff (d : Cmd) (n : ℕ) (t : Mem) :
    reaches (assembly d) (atLoc d [d]) (atLoc d []) n t ↔ Runs d (init n) t := by
  constructor
  · have aux (x y : State d × Mem) (h : ReflTransGen (step (assembly d)) x y) :
        finishes y.1.val y.2 t → finishes x.1.val x.2 t := by
      induction h with
      | refl => exact id
      | @tail a b _ hs ih =>
        have hc := closed (P := fun x => x ∈ sites d []) d [] (fun _ h => h) trivial _ a.1.property
        exact fun hy => ih (pull hc hs hy)
    intro h
    have he := aux _ _ h
    simp only [atLoc_val (sites_head d []),atLoc_val (sites_ret d []),finishes] at he
    obtain ⟨u,hu,rfl⟩ := he trivial
    exact hu
  · intro h
    exact emit h d [] (fun _ h => h)


private def bound : Cmd → ℕ
  | skip => 0
  | inc i => i + 1
  | seq a b => max (bound a) (bound b)
  | loop i a => max (i+1) (bound a)

private theorem frame {d : Cmd} {s t : Mem} (h : Runs d s t) (j : ℕ) (hj : bound d ≤ j) :
    t j = s j := by
  induction h with
  | skip | done => rfl
  | inc =>
    simp only [bound] at hj
    exact put_other (by omega) ..
  | seq _ _ ia ib =>
    rw [bound,max_le_iff] at hj
    exact (ib hj.2).trans (ia hj.1)
  | @more s t u i a _ _ _ ia ib =>
    have hj' : i+1 ≤ j ∧ bound a ≤ j := max_le_iff.mp hj
    exact (ib hj).trans ((ia hj'.2).trans (put_other (by omega) ..))

private def erase : ℕ → Cmd
  | 0 => skip
  | k+1 => seq (clear k) (erase k)

private theorem erase_run (k : ℕ) (s : Mem) (h : ∀ j ≥ k, s j = 0) :
    Runs (erase k) s (fun _ => 0) := by
  induction k generalizing s with
  | zero =>
    have he : s = fun _ => 0 := funext fun j => h j (Nat.zero_le _)
    rw [he]
    exact .skip
  | succ k ih =>
    refine .seq (clear_run k s) (ih _ ?_)
    intro j hj
    by_cases h' : j = k
    · subst j; simp
    · rw [put_other h',h _ (by omega)]

private def cleaned (d : Cmd) := seq d (erase (bound d + 1))

private theorem clean_run {d : Cmd} {n : ℕ} {s : Mem} (h : Runs d (init n) s) :
    Runs (cleaned d) (init n) (fun _ => 0) := by
  refine .seq h (erase_run _ _ ?_)
  intro j hj
  rw [frame h j (by omega)]
  simp [init,show j ≠ 0 by omega]

/-- Turn the halting set of a single command into conventional finite control.
Erasing every register the program can touch gives one acceptance target. -/
theorem lower {c : Cmd} (h : ¬ REPred fun n => ¬ ∃ t, Runs c (init n) t) :
    Nonempty HardProgram := by
  classical
  let d := cleaned c
  let T := assembly d
  let a := atLoc d [d]
  let z := atLoc d []
  have forward (n : ℕ) (s : Mem) (hr : Runs c (init n) s) :
      reaches T a z n (fun _ => 0) :=
    (assembly_iff d n _).mpr (clean_run hr)
  have backward (n : ℕ) (s : Mem) (hr : reaches T a z n s) : ∃ t, Runs c (init n) t := by
    have ht : Runs (seq c (erase (bound c + 1))) (init n) s := (assembly_iff d n s).mp hr
    cases ht with
    | seq h _ => exact ⟨_,h⟩
  have finite : Finite (State d) := by
    exact (List.finite_toSet (sites d [])).to_subtype
  refine ⟨⟨State d,finite,T,a,z,?_,?_,?_⟩⟩
  · simp [T,z,assembly,atLoc_val (sites_ret d []),op]
  · intro n s hr
    obtain ⟨v,hv⟩ := backward n s hr
    exact forward n v hv
  · intro hre
    apply h
    refine hre.of_eq fun n => not_congr ?_
    constructor
    · rintro ⟨t,ht⟩
      exact backward n t ht
    · rintro ⟨v,hv⟩
      exact ⟨_,forward n v hv⟩

end K516.Counter
