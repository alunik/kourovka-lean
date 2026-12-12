import K2085.Switch
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Voltage

variable {α V I : Type} [Fintype I] {w : Word α}
variable (R : Rich w V I)

theorem state_edge (s : V × Phase w) :
    StateAt w R.p (EdgeAt w R.p s).2 s.2 = s := by
  rcases s with ⟨v,j⟩
  cases h : (rhs w j).2 <;> simp [StateAt, EdgeAt, adv, step, h]

theorem edge_state (u : V) (j : Phase w) :
    EdgeAt w R.p (StateAt w R.p u j) = ((rhs w j).1,u) := by
  cases h : (rhs w j).2 <;> simp [StateAt, EdgeAt, adv, step, h]

theorem tr_live {a : I} {s : V × Phase w} (h : R.tr s = some a) : R.live s :=
  (R.ordinary s).mpr (by simp [h])

theorem tr_stable (s : V × Phase w) : R.tr (adv w R.p s) = R.tr s := by
  by_cases h : R.live s
  · exact ((R.orbit s _ h).mpr ⟨1,by simp⟩).symm
  · have h' := mt (R.stable s).mp h
    rw [R.ordinary, not_not] at h h'
    exact h'.trans h.symm

def root (a : I) : V × Phase w := (R.onto a).choose

@[simp] theorem tr_root (a : I) : R.tr (root R a) = some a := (R.onto a).choose_spec

def base (a : I) (d : ℕ) : V × Phase w := (adv w R.p ^ d) (root R a)

@[simp] theorem base_zero (a : I) : base R a 0 = root R a := rfl

theorem base_succ (a : I) (d : ℕ) : base R a (d+1) = adv w R.p (base R a d) := by
  simp [base, pow_succ']

@[simp] theorem tr_base (a : I) (d : ℕ) : R.tr (base R a d) = some a := by
  induction d with
  | zero => simp
  | succ d ih => rw [base_succ, tr_stable, ih]

variable [Fintype V]

def orbitSet (a : I) : Finset (V × Phase w) :=
  Finset.univ.filter fun s => R.tr s = some a

@[simp] theorem mem_orbitSet (a : I) (s : V × Phase w) :
    s ∈ orbitSet R a ↔ R.tr s = some a := by simp [orbitSet]

theorem cycle (a : I) : (adv w R.p).IsCycleOn (orbitSet R a) := by
  refine ⟨(adv w R.p).bijOn (fun s => ?_), ?_⟩
  · simp only [Finset.mem_coe, mem_orbitSet, tr_stable]
  · intro s hs t ht
    have hs' := (mem_orbitSet R _ _).mp hs
    have ht' := (mem_orbitSet R _ _).mp ht
    obtain ⟨n,hn⟩ := (R.orbit s t (tr_live R hs')).mp (hs'.trans ht'.symm)
    exact ⟨n,by simpa using hn⟩

def period (a : I) : ℕ := (orbitSet R a).card

theorem period_pos (a : I) : 0 < period R a :=
  Finset.card_pos.mpr ⟨root R a, by simp⟩

@[simp] theorem base_return (a : I) : base R a (period R a) = root R a :=
  (cycle R a).pow_card_apply (by simp)

theorem base_uniq {a : I} {d e : ℕ} (hd : d < period R a) (he : e < period R a)
    (h : base R a d = base R a e) : d = e :=
  (cycle R a).injOn_pow_apply (a := root R a) (by simp) hd he h

theorem base_covers {a : I} {s : V × Phase w} (h : R.tr s = some a) :
    ∃ d < period R a, base R a d = s :=
  (cycle R a).exists_pow_eq (a := root R a) (by simp) ((mem_orbitSet R _ _).mpr h)

def sign (s : V × Phase w) : ℤ := if (rhs w s.2).2 then 1 else -1

def form (a : I) (e : α × V) : ℤ :=
  ∑ d ∈ Finset.range (period R a),
    if EdgeAt w R.p (base R a d) = e then sign (base R a d) else 0

variable {R} {x : α} {i : AtGen w x}

omit [Fintype V] in
theorem single_edge {u : V} {f : AtGen w x ↪ I}
    (hf : ∀ j : AtGen w x, R.tr (StateAt w R.p u j.val) = some (f j))
    {s : V × Phase w} (hs : EdgeAt w R.p s = (x,u)) :
    ∃ j : AtGen w x, R.tr s = some (f j) ∧ s = StateAt w R.p u j.val := by
  let j : AtGen w x := ⟨s.2, congrArg Prod.fst hs⟩
  have he := state_edge R s
  rw [hs] at he
  exact ⟨j, (congrArg R.tr he).symm.trans (hf j), he.symm⟩

theorem exclusive_edge (hr : Room R x i) (a : I) (S : Finset I)
    (ha : a ∉ S) (hS : S.card ≤ 4 * w.length + 4) :
    ∃ e, form R a e ≠ 0 ∧ ∀ b ∈ S, form R b e = 0 := by
  obtain ⟨u,f,hi,hf,hf'⟩ := hr a S ha hS
  refine ⟨(x,u),?_,?_⟩
  · have hit := hf' i
    rw [hi] at hit
    obtain ⟨d,hd,h⟩ := base_covers R hit
    unfold form
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd)]
    · rw [h, edge_state, i.property, ite_eq_left rfl]
      unfold sign
      split <;> simp
    · intro e he hed
      apply ite_eq_right
      intro he'
      obtain ⟨j,hj,hj'⟩ := single_edge hf' he'
      rw [tr_base, ← hi] at hj
      have hji := f.injective (Option.some.inj hj)
      subst j
      exact hed (base_uniq R (Finset.mem_range.mp he) hd (hj'.trans h.symm))
  · intro b hb
    apply Finset.sum_eq_zero
    intro d _
    apply ite_eq_right
    intro h
    obtain ⟨j,hj,_⟩ := single_edge hf' h
    rw [tr_base] at hj
    exact hf j (Option.some.inj hj ▸ hb)

end K2085.Voltage
