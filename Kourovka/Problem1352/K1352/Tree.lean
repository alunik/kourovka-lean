import K1352.TreeModel

/-! The common carrier, with rooted incidence and essential children. -/
noncomputable section
open Classical
namespace K1352.Tree
variable {I : Type} {C : I → Theory} {Y : Type} {i : I}

def kids (x : Carrier C) : Finset (Carrier C) :=
  match root x.val with
  | none => ∅
  | some i => (support (C i) (unpack i x.val)).subtype (Good C)

theorem mem_kids {x y : Carrier C} (e : root x.val = some i) :
    y ∈ kids x ↔ Ess (C i) (unpack i x.val) y.val := by
  rw [kids, e]
  exact Finset.mem_subtype.trans mem_support

theorem is_var (x : Carrier C) (h : root x.val = none) : ∃ n, x = gen C n := by
  obtain ⟨x,hx⟩ := x
  cases hx with
  | leaf n => exact ⟨n,rfl⟩
  | node => cases h

theorem lower {x y : Carrier C} (k : y ∈ kids x) : depth y.val < depth x.val := by
  obtain ⟨x,hx⟩ := x
  cases hx with
  | leaf n =>
    change y ∈ (∅ : Finset (Carrier C)) at k
    exact (Finset.notMem_empty _ k).elim
  | node i t n np sub alt =>
    have he := (mem_kids (i := i) rfl).mp k
    change Ess (C i) (unpack i (node i t)) y.val at he
    rw [unpack_node] at he
    exact Nat.lt_succ_of_lt (code_lt t _ he.mem)

theorem det (p : Proper (C i)) {B : Model (C i) Y} {f g : Carrier C → Y}
    {x : Carrier C} (e : root x.val = some i) (hf : Pres (model p) B f)
    (hg : Pres (model p) B g) (k : ∀ y ∈ kids x, f y = g y) : f x = g x := by
  rw [pres_repr p hf x, pres_repr p hg x]
  apply eval_eq
  intro y hy
  exact k (back y) ((mem_kids e).mpr (by
    rw [val_back (valid_unpack i x.property y hy).1]
    exact hy))

def index : Raw C → ℕ
  | .leaf n => n
  | _ => 0

theorem fresh (s : Finset (Raw C)) : ∃ n : ℕ, Raw.leaf n ∉ s := by
  refine ⟨s.sup index + 1, ?_⟩
  intro h
  exact (Nat.not_succ_le_self _) (Finset.le_sup (f := index) h)

/-- Replace the chosen name by a fresh generator. If that replacement
preserved the vertex, every pair of valuations witnessing essentiality
would agree, by assigning the second value to the new generator. -/
theorem essential (p : Proper (C i)) {x y : Carrier C} (e : root x.val = some i)
    (k : y ∈ kids x) :
    ∃ f g : Carrier C → Carrier C, Pres (model p) (model p) f ∧
      Pres (model p) (model p) g ∧
      (∀ z, root z.val ≠ some i → z ≠ y → f z = g z) ∧ f x ≠ g x := by
  let t := unpack i x.val
  obtain ⟨n,hn⟩ := fresh (names t)
  let r := gen C n
  let a : Raw C → Carrier C := fun u => if u = y.val then r else back u
  let g := ev i (model p) a
  refine ⟨id, g, Pres.ident _, ev_pres p _ _, ?_, ?_⟩
  · intro z hz d
    have ne : z.val ≠ y.val := fun eq => d (Subtype.ext eq)
    change z = ev i (model p) a z
    rw [ev_alien _ a z hz]
    simp [a,ne,back_val]
  · obtain ⟨Y,B,b,c,agree,ne⟩ := (mem_kids e).mp k
    let q : Raw C → Y := fun u => if u = r.val then c y.val else b u
    have qb : ∀ u ∈ names t, q u = b u := by
      intro u hu
      have d : u ≠ r.val := fun eq => hn (show r.val ∈ names t by rw [← eq]; exact hu)
      exact ite_eq_right d
    have lhs : ev i B q x = t.eval B.op b := eval_names t B.op q b qb
    have rhs : ev i B q (g x) = t.eval B.op c := by
      change ev i B q (t.eval (ops p) a) = _
      rw [eval_map (ev_ops p B q)]
      apply eval_eq
      intro u hu
      change ev i B q (a u) = c u
      by_cases d : u = y.val
      · subst u
        have hr : root r.val ≠ some i := by simp [r,gen,root]
        simp [a,ev_alien B q r hr,q]
      · obtain ⟨good,alt⟩ := valid_unpack i x.property _ hu
        rw [show a u = back u from ite_eq_right d,
          ev_alien B q (back u) (by rwa [val_back good]), val_back good, qb u hu.mem]
        exact agree _ d
    intro eq
    exact ne (lhs.symm.trans ((congrArg (ev i B q) eq).trans rhs))

def forest (p : ∀ i, Proper (C i)) : Forest C (Carrier C) where
  m := fun i => model (p i)
  v := gen C
  root := fun x => root x.val
  kids := kids
  ht := fun x => depth x.val
  vinj := by
    intro n m h
    exact Raw.leaf.inj (congrArg Subtype.val h)
  vroot := fun _ => rfl
  isVar := is_var
  vkids := fun _ => rfl
  lower := lower
  alien := by
    intro x y i e k
    exact (valid_unpack i x.property _ ((mem_kids e).mp k)).2
  free := fun i B a => extend (p i) B a
  det := by
    intro Y i B f g x e hf hg k
    exact det (p i) e hf hg k
  ess := by
    intro x y i e k
    exact essential (p i) e k

end K1352.Tree

namespace K1352

theorem exists_forest {I : Type} (T : I → Theory)
    (h : ∀ i, ∃ X : Type, Nontrivial X ∧ Nonempty (Model (T i) X)) :
    ∃ X : Type, Nonempty (Forest T X) := by
  refine ⟨Tree.Carrier T, ⟨Tree.forest ?_⟩⟩
  intro i
  obtain ⟨X, ⟨a,b,d⟩, ⟨B⟩⟩ := h i
  exact ⟨X, B, a, b, d⟩

end K1352
