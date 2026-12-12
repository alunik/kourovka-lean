import K1352.TreeRaw

/-! Single-colour free models on the common carrier of reduced trees. -/
noncomputable section
open Classical
namespace K1352.Tree
variable {I : Type} {C : I → Theory} {X Y Z : Type}

abbrev Carrier (C : I → Theory) := {x : Raw C // Good C x}

def gen (C : I → Theory) (n : ℕ) : Carrier C := ⟨.leaf n, .leaf n⟩

def back (x : Raw C) : Carrier C :=
  if h : Good C x then ⟨x,h⟩ else gen C 0

theorem back_val (x : Carrier C) : back x.val = x := by
  rw [back, dite_eq_left x.property]

theorem val_back {x : Raw C} (h : Good C x) : (back x).val = x := by
  rw [back, dite_eq_left h]

variable {i : I}

theorem valid_app (o : (C i).Op) (a : Fin ((C i).ar o) → Carrier C) :
    Valid i (.app o fun j => unpack i (a j).val) := by
  intro x hx
  obtain ⟨j,hj⟩ := ess_app hx
  exact valid_unpack i (a j).property x hj

def ops (p : Proper (C i)) : Ops (C i).toSig (Carrier C) :=
  fun o a => ⟨_, (valid_pack p (valid_app o a)).1⟩

def ev (i : I) (B : Model (C i) Y) (a : Raw C → Y) (x : Carrier C) : Y :=
  (unpack i x.val).eval B.op a

theorem ev_alien (B : Model (C i) Y) (a : Raw C → Y) (x : Carrier C)
    (hx : root x.val ≠ some i) : ev i B a x = a x.val := by
  rw [ev, unpack_alien hx]
  rfl

theorem ev_ops (p : Proper (C i)) (B : Model (C i) Y) (a : Raw C → Y)
    (o : (C i).Op) (b : Fin ((C i).ar o) → Carrier C) :
    ev i B a (ops p o b) = B.op o (fun k => ev i B a (b k)) :=
  (valid_pack p (valid_app o b)).2 B a

theorem separate (p : Proper (C i)) {x y : Carrier C}
    (h : ∀ {Y : Type} (B : Model (C i) Y) (f : Raw C → Y), ev i B f x = ev i B f y) :
    x = y := by
  have he : Same (C i) (unpack i x.val) (unpack i y.val) := by
    intro Y B f
    exact h B f
  exact Subtype.ext ((pack_unpack p x.property).symm.trans
    ((pack_eq he).trans (pack_unpack p y.property)))

theorem eval_map {S : Sig} {P : Ops S X} {Q : Ops S Y} {a : X → Y}
    (h : ∀ o b, a (P o b) = Q o (fun k => a (b k))) (v : Z → X) (t : Tm S Z) :
    a (t.eval P v) = t.eval Q (a ∘ v) := by
  induction t with
  | var => rfl
  | app o ts ih =>
    simp only [Tm.eval, h]
    exact congrArg (Q o) (funext ih)

def model (p : Proper (C i)) : Model (C i) (Carrier C) where
  op := ops p
  sat := by
    intro e he a
    apply separate p
    intro Y B f
    rw [eval_map (ev_ops p B f), eval_map (ev_ops p B f)]
    exact B.sat e he _

theorem ev_pres (p : Proper (C i)) (B : Model (C i) Y) (a : Raw C → Y) :
    Pres (model p) B (ev i B a) := ev_ops p B a

theorem ev_back (p : Proper (C i)) (x : Carrier C) :
    ev i (model p) back x = x := by
  apply separate p
  intro Y B a
  change ev i B a ((unpack i x.val).eval (ops p) back) = _
  rw [eval_map (ev_ops p B a)]
  apply eval_eq
  intro y hy
  obtain ⟨good,alt⟩ := valid_unpack i x.property y hy
  change ev i B a (back y) = a y
  rw [ev_alien B a (back y) (by rwa [val_back good]), val_back good]

theorem pres_repr (p : Proper (C i)) {B : Model (C i) Y} {f : Carrier C → Y}
    (hf : Pres (model p) B f) (x : Carrier C) :
    f x = ev i B (f ∘ back) x := by
  calc
    _ = f (ev i (model p) back x) := congrArg f (ev_back p x).symm
    _ = _ := eval_map hf back (unpack i x.val)

theorem extend (p : Proper (C i)) (B : Model (C i) Y) (a : Carrier C → Y) :
    ∃ f : Carrier C → Y, Pres (model p) B f ∧ ∀ z, root z.val ≠ some i → f z = a z := by
  refine ⟨ev i B (a ∘ back), ev_pres p B _, ?_⟩
  intro z hz
  rw [ev_alien B _ z hz]
  exact congrArg a (back_val z)

end K1352.Tree
