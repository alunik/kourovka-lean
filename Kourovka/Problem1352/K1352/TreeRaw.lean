import K1352.TreeSupport
/-! Codes for labelled trees. Every occurrence of an alien name is enclosed
in an atom, so no parse of a single-colour label can cross a name boundary. -/
noncomputable section
open Classical
namespace K1352.Tree
variable {I : Type}

inductive Raw (C : I → Theory) where
  | leaf (n : ℕ)
  | atom (x : Raw C)
  | op (i : I) (a : (C i).Op) (us : Fin ((C i).ar a) → Raw C)
  | tag (i : I) (x : Raw C)

variable {C : I → Theory}
abbrev Label (C : I → Theory) (i : I) := Tm (C i).toSig (Raw C)

def root : Raw C → Option I
  | .tag i _ => some i
  | _ => none

def depth : Raw C → ℕ
  | .leaf _ => 0
  | .atom x => depth x + 1
  | .op _ _ us => (Finset.univ.sup fun j => depth (us j)) + 1
  | .tag _ x => depth x + 1

def code (i : I) : Label C i → Raw C
  | .var x => .atom x
  | .app a us => .op i a (fun j => code i (us j))

theorem code_inj (i : I) : Function.Injective (code (C := C) i) := by
  intro t
  induction t with
  | var x =>
    intro u h
    cases u with
    | var y =>
      have e : x = y := Raw.atom.inj h
      rw [e]
    | app => cases h
  | app a us ih =>
    intro u h
    cases u with
    | var => cases h
    | app b vs =>
      simp only [code] at h
      obtain ⟨_, e, k⟩ := Raw.op.inj h
      have e' : a = b := eq_of_heq e
      subst b
      have f := eq_of_heq k
      exact congrArg (Tm.app a) (funext fun j => ih j (congrFun f j))

theorem code_lt {i : I} (t : Label C i) (x : Raw C) (h : x ∈ names t) :
    depth x < depth (code i t) := by
  induction t with
  | var y =>
    have e : x = y := by simpa [names] using h
    subst y
    exact Nat.lt_succ_self _
  | app a us ih =>
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp h
    simp only [code, depth]
    apply Nat.lt_succ_of_le
    exact Nat.le_trans (Nat.le_of_lt (ih j hx)) (Finset.le_sup
      (f := fun k => depth (code i (us k))) hj)

def node (i : I) (t : Label C i) : Raw C := .tag i (code i t)

theorem node_inj (i : I) : Function.Injective (node (C := C) i) := by
  intro t u h
  exact code_inj i (Raw.tag.inj h).2

instance : Nonempty (Label C i) := ⟨.var (.leaf 0)⟩

def unpack (i : I) (x : Raw C) : Label C i :=
  if root x = some i then Function.invFun (node i) x else .var x

theorem unpack_node {i : I} (t : Label C i) : unpack i (node i t) = t := by
  rw [unpack, ite_eq_left (show root (node i t) = some i from rfl)]
  exact Function.leftInverse_invFun (node_inj i) t

theorem unpack_alien {i : I} {x : Raw C} (h : root x ≠ some i) :
    unpack i x = .var x := ite_eq_right h

def IsProj (i : I) (t : Label C i) : Prop := ∃ x, Same (C i) t (.var x)

def pack (i : I) (t : Label C i) : Raw C :=
  if h : IsProj i (norm (C i) t) then Classical.choose h else node i (norm (C i) t)

theorem pack_eq {i : I} {t u : Label C i} (h : Same (C i) t u) : pack i t = pack i u := by
  unfold pack
  rw [norm_eq h]

theorem pack_var {i : I} (p : Proper (C i)) (x : Raw C) : pack i (.var x) = x := by
  have h : IsProj i (norm (C i) (.var x)) := ⟨x, norm_same _⟩
  rw [pack, dite_eq_left h]
  exact same_var p (Same.trans (Same.symm (Classical.choose_spec h)) (norm_same _))

inductive Good (C : I → Theory) : Raw C → Prop where
  | leaf (n : ℕ) : Good C (.leaf n)
  | node (i : I) (t : Label C i)
      (normal : norm (C i) t = t) (np : ¬ IsProj i t)
      (sub : ∀ x, Ess (C i) t x → Good C x)
      (alt : ∀ x, Ess (C i) t x → root x ≠ some i) :
      Good C (Tree.node i t)

def Valid (i : I) (t : Label C i) : Prop :=
  ∀ x, Ess (C i) t x → Good C x ∧ root x ≠ some i

theorem valid_unpack {x : Raw C} (i : I) (h : Good C x) : Valid i (unpack i x) := by
  by_cases e : root x = some i
  · cases h with
    | leaf => cases e
    | node j t n np sub alt =>
      have eq : j = i := Option.some.inj e
      subst j
      rw [unpack_node]
      exact fun x hx => ⟨sub x hx, alt x hx⟩
  · rw [unpack_alien e]
    intro y hy
    rw [ess_var_eq hy]
    exact ⟨h,e⟩

theorem pack_unpack {x : Raw C} {i : I} (p : Proper (C i)) (h : Good C x) :
    pack i (unpack i x) = x := by
  by_cases e : root x = some i
  · cases h with
    | leaf => cases e
    | node j t n np sub alt =>
      have eq : j = i := Option.some.inj e
      subst j
      rw [unpack_node, pack, n, dite_eq_right np]
  · rw [unpack_alien e, pack_var p]

theorem valid_pack {i : I} (p : Proper (C i)) {t : Label C i} (h : Valid i t) :
    Good C (pack i t) ∧ Same (C i) (unpack i (pack i t)) t := by
  rw [pack]
  split
  next he =>
    have e : Same (C i) (.var (Classical.choose he)) t :=
      Same.trans (Same.symm (Classical.choose_spec he)) (norm_same _)
    obtain ⟨good,alt⟩ := h _ ((ess_var p _).congr e)
    rw [unpack_alien alt]
    exact ⟨good,e⟩
  next he =>
    rw [unpack_node]
    exact ⟨.node i _ (norm_eq (norm_same t)) he
      (fun x hx => (h x (hx.congr (norm_same t))).1)
      (fun x hx => (h x (hx.congr (norm_same t))).2), norm_same t⟩

end K1352.Tree
