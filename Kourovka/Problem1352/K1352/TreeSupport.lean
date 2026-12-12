import K1352.Forest
import Mathlib.Data.Finset.Lattice.Fold

/-! Semantic support over a single theory. A term with empty support still
represents a constant, using any dummy variable. -/
noncomputable section
open Classical
namespace K1352.Tree
variable {S : Sig} {T : Theory} {X Y Z : Type}

def names : Tm S X → Finset X
  | .var x => {x}
  | .app _ ts => Finset.univ.biUnion fun a => names (ts a)

theorem eval_names (t : Tm S X) (M : Ops S Y) (f g : X → Y)
    (h : ∀ x ∈ names t, f x = g x) : t.eval M f = t.eval M g := by
  induction t with
  | var x => exact h x (by simp [names])
  | app i ts ih =>
    apply congrArg (M i)
    funext j
    apply ih j
    intro x hx
    exact h x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)

def Same (T : Theory) (s t : Tm T.toSig X) : Prop :=
  ∀ {Y : Type} (M : Model T Y) (f : X → Y), s.eval M.op f = t.eval M.op f

theorem Same.symm {s t : Tm T.toSig X} (h : Same T s t) : Same T t s :=
  fun M f => (h M f).symm

theorem Same.trans {r s t : Tm T.toSig X} (h : Same T r s) (k : Same T s t) :
    Same T r t := fun M f => (h M f).trans (k M f)

def equ (T : Theory) (X : Type) : Setoid (Tm T.toSig X) where
  r := Same T
  iseqv := ⟨fun _ => by intro Y M f; rfl, fun h => Same.symm h, fun h k => Same.trans h k⟩

def norm (T : Theory) (t : Tm T.toSig X) : Tm T.toSig X :=
  (Quotient.mk (equ T X) t).out

theorem norm_same (t : Tm T.toSig X) : Same T (norm T t) t :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (equ T X) t))

theorem norm_eq {t u : Tm T.toSig X} (h : Same T t u) : norm T t = norm T u :=
  congrArg Quotient.out (Quotient.sound (s := equ T X) h)

def Ess (T : Theory) (t : Tm T.toSig X) (a : X) : Prop :=
  ∃ (Y : Type) (M : Model T Y) (f g : X → Y),
    (∀ x, x ≠ a → f x = g x) ∧ t.eval M.op f ≠ t.eval M.op g

theorem Ess.mem {t : Tm T.toSig X} {x : X} (h : Ess T t x) : x ∈ names t := by
  obtain ⟨Y, M, f, g, k, d⟩ := h
  by_contra hn
  apply d
  apply eval_names
  intro y hy
  exact k y (fun e => hn (e ▸ hy))

theorem Ess.congr {t u : Tm T.toSig X} {x : X} (h : Ess T t x) (e : Same T t u) :
    Ess T u x := by
  obtain ⟨Y, M, f, g, k, d⟩ := h
  exact ⟨Y, M, f, g, k, by rw [← e M f, ← e M g]; exact d⟩

def support (T : Theory) (t : Tm T.toSig X) : Finset X :=
  (names t).filter (Ess T t)

theorem mem_support {t : Tm T.toSig X} {x : X} : x ∈ support T t ↔ Ess T t x :=
  Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨h.mem, h⟩⟩

theorem eval_eq (t : Tm T.toSig X) (M : Model T Y) (f g : X → Y)
    (h : ∀ x, Ess T t x → f x = g x) : t.eval M.op f = t.eval M.op g := by
  suffices aux : ∀ s : Finset X, ∀ u : X → Y, (∀ x, Ess T t x → u x = g x) →
      (∀ x ∈ names t, x ∉ s → u x = g x) → t.eval M.op u = t.eval M.op g from
    aux (names t) f h (fun _ hx hn => (hn hx).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u _ k
    exact eval_names t M.op u g (fun x hx => k x hx (Finset.notMem_empty x))
  | insert a s _ ih =>
    intro u he k
    let w := fun x => if x = a then g x else u x
    have e : t.eval M.op u = t.eval M.op w := by
      by_cases ha : Ess T t a
      · have eq : u = w := by
          funext x
          by_cases hx : x = a
          · subst x; exact (he a ha).trans (by simp [w])
          · simp [w,hx]
        rw [eq]
      · by_contra d
        exact ha ⟨Y,M,u,w,fun x hx => by simp [w,hx],d⟩
    refine e.trans (ih w ?_ ?_)
    · intro x hx
      simp [w,he x hx]
    · intro x hx hn
      by_cases hxa : x = a
      · simp [w,hxa]
      · simp [w,hxa,k x hx (by simp [hxa,hn])]

theorem ess_app {i : T.Op} {ts : Fin (T.ar i) → Tm T.toSig X}
    {x : X} (h : Ess T (.app i ts) x) : ∃ j, Ess T (ts j) x := by
  obtain ⟨Y,M,f,g,k,d⟩ := h
  by_contra hn
  apply d
  apply congrArg (M.op i)
  funext j
  by_contra hd
  exact hn ⟨j,Y,M,f,g,k,hd⟩

def Proper (T : Theory) : Prop :=
  ∃ (Y : Type) (_M : Model T Y) (a b : Y), a ≠ b

theorem ess_var (h : Proper T) (x : X) : Ess T (.var x) x := by
  obtain ⟨Y,M,a,b,d⟩ := h
  exact ⟨Y,M,fun _ => a,fun z => if z = x then b else a,
    fun z hz => by simp [hz], by simpa [Tm.eval] using d⟩

theorem ess_var_eq {x y : X} (h : Ess T (.var x) y) : y = x := by
  simpa [names] using h.mem

theorem same_var (h : Proper T) {x y : X} (e : Same T (.var x) (.var y)) : x = y :=
  ess_var_eq ((ess_var h x).congr e)

end K1352.Tree
