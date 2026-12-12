import Caprace.Schreier
import Caprace.Regularity

/-!
# Finite independent forests

The same finite value type is used at every address. One component is read
according to the transition sign. The other component is unused. This lets
the coupling swap a complete coordinate without dependent casts.
-/

noncomputable section
open scoped Classical
open Finset
namespace Caprace
open Schreier

variable {n R : ℕ} {s t : Bool}

namespace Schreier.Letter

/-- Reading an address from the latest transition to the root. The root
sentinel is precisely the forbidden child of opposite type at index zero. -/
def code : {s : Bool} → Letter n s → ℕ → Bool × Fin (n+1)
  | s, .root _, _ => (!s,0)
  | _, .child _ (t := t) _ i _, 0 => (t,i)
  | _, .child _ y _ _, j+1 => code y j

theorem code_inj {x y : Letter n s} (hx : x.height ≤ R) (hy : y.height ≤ R)
    (h : ∀ j < R, x.code j = y.code j) : x = y := by
  induction R generalizing s with
  | zero =>
    cases x <;> simp [height] at hx
  | succ R ih =>
    have hz := h 0 (by omega)
    cases x with
    | root s =>
      cases y with
      | root => rfl
      | @child s t y i ok =>
        simp only [code, Prod.mk.injEq] at hz
        rcases ok with rfl | hne
        · cases t <;> simp at hz
        · exact (hne hz.2.symm).elim
    | @child s t x i ok =>
      cases y with
      | root =>
        simp only [code, Prod.mk.injEq] at hz
        rcases ok with rfl | hne
        · cases t <;> simp at hz
        · exact (hne hz.2).elim
      | @child s u y j good =>
        simp only [code, Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        have hxy : x = y :=
          ih (Nat.le_of_succ_le_succ hx) (Nat.le_of_succ_le_succ hy)
            (fun l hl => h (l+1) (Nat.succ_lt_succ hl))
        subst y
        rfl

end Schreier.Letter

structure Address (n R : ℕ) where
  dst : Bool
  src : Bool
  y : Letter n src
  bound : y.height ≤ R

namespace Address

def height (i : Address n R) : ℕ := i.y.height

def encode (i : Address n R) : Bool × Bool × (Fin R → Bool × Fin (n+1)) :=
  (i.dst, i.src, fun j => i.y.code j.val)

theorem encode_injective : Function.Injective (encode (n := n) (R := R)) := by
  rintro ⟨s,t,x,hx⟩ ⟨s',t',y,hy⟩ he
  simp only [encode, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, he⟩ := he
  have h := Letter.code_inj hx hy (fun j hj => congrFun he ⟨j,hj⟩)
  subst y
  rfl

instance : Fintype (Address n R) := Fintype.ofInjective encode encode_injective

end Address

abbrev ForestValue (n : ℕ) := Equiv.Perm (Fin (n+1)) × Equiv.Perm (Fin n)
abbrev Forest (n R : ℕ) := Address n R → ForestValue n

namespace Forest

def lift (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p.symm i).succ)
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv x := by cases x using Fin.cases <;> simp

@[simp] theorem lift_zero (p : Equiv.Perm (Fin n)) : lift p 0 = 0 := rfl

@[simp] theorem lift_succ (p : Equiv.Perm (Fin n)) (i : Fin n) :
    lift p i.succ = (p i).succ := by simp [lift]

def data (D : Forest n R) : Data n where
  perm s := fun {t} y => if h : y.height ≤ R then
    if t = s then (D ⟨s,t,y,h⟩).1 else lift (D ⟨s,t,y,h⟩).2
    else Equiv.refl _
  fix s := by
    intro t y h
    split
    · simp
    · simp

def history (D : Forest n R) (j : ℕ) : Forest n R :=
  fun i => if i.height < j then D i else 1

theorem history_eq_iff {D D' : Forest n R} {j : ℕ} :
    D.history j = D'.history j ↔ ∀ i, i.height < j → D i = D' i := by
  constructor
  · intro h i hi
    simpa [history, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i.height < j
    · simpa [history, hi] using h i hi
    · simp [history, hi]

theorem history_eq_of_le {D D' : Forest n R} {j k : ℕ}
    (h : D.history j = D'.history j) (hk : k ≤ j) : D.history k = D'.history k :=
  history_eq_iff.mpr (fun i hi => history_eq_iff.mp h i (lt_of_lt_of_le hi hk))

theorem perm_of_history_eq {D D' : Forest n R} {j : ℕ}
    (h : D.history j = D'.history j) (s : Bool) {t : Bool} (y : Letter n t)
    (hy : y.height < j) : D.data.perm s y = D'.data.perm s y := by
  by_cases hb : y.height ≤ R
  · have he := history_eq_iff.mp h ⟨s,t,y,hb⟩ hy
    simp [data, hb, he]
  · simp [data, hb]

@[simp] theorem history_history {j k : ℕ} (D : Forest n R) (h : k ≤ j) :
    (D.history j).history k = D.history k := by
  apply history_eq_iff.mpr
  intro i hi
  simp [history, lt_of_lt_of_le hi h]

theorem history_full (D : Forest n R) {j : ℕ} (hj : R < j) : D.history j = D := by
  funext i
  have hi : i.height < j := lt_of_le_of_lt i.bound hj
  simp [history, hi]

theorem perm_same (D : Forest n R) (y : Letter n s) (hy : y.height ≤ R) :
    D.data.perm s y = (D ⟨s,s,y,hy⟩).1 := by simp [data, hy]

theorem perm_opp (D : Forest n R) (y : Letter n t) (hy : y.height ≤ R) (hne : t ≠ s) :
    D.data.perm s y = lift (D ⟨s,t,y,hy⟩).2 := by simp [data, hy, hne]

theorem history_update (D : Forest n R) (i : Address n R) (v : ForestValue n)
    {j : ℕ} (hi : j ≤ i.height) :
    history (Function.update D i v) j = D.history j := by
  apply history_eq_iff.mpr
  intro a ha
  have h : a ≠ i := fun he => (lt_of_lt_of_le ha hi).ne (congrArg Address.height he)
  exact Function.update_of_ne h _ _

end Forest

/-- Tests include even nonreduced and empty words. They can be discarded
later without increasing the count. -/
structure RegularTest (n N : ℕ) where
  src : Bool
  word : List (Letter n src × Bool)
  signs : List Bool
  length : word.length ≤ N
  depth : ∀ x ∈ word, x.1.height ≤ N+1
  steps : signs.length ≤ N

namespace RegularTest

variable {N : ℕ}

abbrev Code (n N : ℕ) :=
  Bool × (Fin N → Option ((Fin (N+1) → Bool × Fin (n+1)) × Bool)) ×
    (Fin N → Option Bool)

def encode (x : RegularTest n N) : Code n N :=
  (x.src,
    fun i => x.word[i.val]?.map (fun a => (fun j : Fin (N+1) => a.1.code j.val, a.2)),
    fun i => x.signs[i.val]?)

private theorem lists_eq {A B : Type*} (f : A → B) {x y : List A}
    (hx : x.length ≤ N) (hy : y.length ≤ N)
    (hinj : ∀ a ∈ x, ∀ b ∈ y, f a = f b → a = b)
    (h : ∀ i : Fin N, x[i.val]?.map f = y[i.val]?.map f) : x = y := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < N
  · have he : x[i]?.map f = y[i]?.map f := h ⟨i,hi⟩
    cases ha : x[i]? with
    | none =>
      cases hb : y[i]? <;> simp_all
    | some a =>
      cases hb : y[i]? with
      | none => simp [ha,hb] at he
      | some b =>
        simp only [ha,hb,Option.map_some,Option.some.injEq] at he
        exact congrArg some (hinj a (List.mem_of_getElem? ha) b (List.mem_of_getElem? hb) he)
  · rw [List.getElem?_eq_none (by omega : x.length ≤ i),
      List.getElem?_eq_none (by omega : y.length ≤ i)]

theorem encode_injective : Function.Injective (encode (n := n) (N := N)) := by
  rintro ⟨s,x,a,hx,hxd,ha⟩ ⟨s',y,b,hy,hyd,hb⟩ he
  simp only [encode, Prod.mk.injEq] at he
  obtain ⟨rfl, hxy, hab⟩ := he
  have hw : x = y := by
    apply lists_eq (fun z => (fun j : Fin (N+1) => z.1.code j.val, z.2)) hx hy _ (congrFun hxy)
    rintro ⟨u,e⟩ hu ⟨v,g⟩ hv he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have h₃ : u = v := Letter.code_inj (hxd _ hu) (hyd _ hv)
      (fun j hj => congrFun h₁ ⟨j,hj⟩)
    exact Prod.ext h₃ h₂
  have hs : a = b := by
    apply lists_eq id ha hb (fun _ _ _ _ h => h)
    intro i
    rw [congrFun hab i]
  subst y b
  rfl

instance : Fintype (RegularTest n N) := Fintype.ofInjective encode encode_injective


private theorem code_bound {d : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    2 * (((2*d)^(N+1)*2+1)^N * (2+1)^N) ≤ d^(20*N^2) := by
  have h₁ : 2*d ≤ d^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hd
  have h₂ : 4 ≤ d^2 := by omega
  have hd0 : 0 < d := by omega
  have hb : 1 ≤ (2*d)^(N+1) := Nat.succ_le_of_lt (by positivity)
  have h₃ : (2*d)^(N+1)*2+1 ≤ d^(2*(N+1)+2) := by
    rw [pow_add d, pow_mul d]
    exact le_trans (show (2*d)^(N+1)*2+1 ≤ (2*d)^(N+1)*4 by omega)
      (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) h₂)
  calc
    _ ≤ d^1 * ((d^(2*(N+1)+2))^N * (d^2)^N) :=
      Nat.mul_le_mul (by simpa) (Nat.mul_le_mul (Nat.pow_le_pow_left h₃ N)
        (Nat.pow_le_pow_left (by omega : 2+1 ≤ d^2) N))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      have hle : N ≤ N^2 := Nat.le_self_pow (by decide) N
      rw [show 1+((2*(N+1)+2)*N+2*N) = 1+2*N^2+6*N by ring]
      omega

theorem card_bound (hn : 2 ≤ n+1) (hN : 1 ≤ N) :
    Fintype.card (RegularTest n N) ≤ (n+1)^(20*N^2) := by
  refine (Fintype.card_le_of_injective encode encode_injective).trans ?_
  simp only [Code, Fintype.card_prod, Fintype.card_bool, Fintype.card_option,
    Fintype.card_fun, Fintype.card_fin]
  exact code_bound hn hN

theorem stop_bound (hn : 2 ≤ n+1)
    (bad : ∀ N, RegularTest n N → Forest n R → Prop) (L : ℕ)
    (htest : ∀ N ∈ Ico 1 L, ∀ i,
      uProb (bad N i) ≤ (((n+1 : ℕ) : ℝ)⁻¹) ^ (64*N^2)) :
    uProb (fun D => ∃ N ∈ Ico 1 L, ∃ i, bad N i D) ≤ (((n+1 : ℕ) : ℝ)⁻¹) ^ 10 := by
  apply uProb_regular_union _ bad L (by exact_mod_cast hn) _ htest
  intro N h
  exact_mod_cast card_bound hn (mem_Ico.mp h).1

end RegularTest

/-- Absolute address digits, with the nonzero states renumbered from zero. -/
def Schreier.Letter.digit : {s : Bool} → Letter n s → ℕ → ℕ
  | _, .root _, _ => 0
  | s, .child _ (t := t) y i _, j =>
    if j = y.height then (if t = s then i.val else i.val-1) else y.digit j

def Address.digit (a : Address n R) : ℕ → ℕ := a.y.digit

/-- An occurrence in a fixed word trajectory. The positive input of a
negative occurrence is the output in the direction of traversal. -/
structure ProbePath (n R : ℕ) (w : ℕ → ℕ) (k : ℕ) where
  height : ℕ
  initial : ℕ → ℕ
  position : Equiv.Perm (Ray w k)
  tree : Ray.TreePerm position
  addr : Fin k → Ray w k → Address n R
  level : ∀ t x, (addr t x).height = height + t.val
  prior : ∀ t x j, j < height → (addr t x).digit j = initial j
  along : ∀ t x (i : Fin k), i.val < t.val →
      (addr t x).digit (height + i.val) = (position x i).val

namespace ProbePath

variable {w : ℕ → ℕ} {k : ℕ}

theorem one_at_address (a : ProbePath n R w k) (t : Fin k)
    (E : Ray w k → Prop) (h : ∀ x y, E x → E y → a.addr t x = a.addr t y) :
    Ray.OnePrefix t.val E := by
  intro x y hx hy i hi
  apply ((a.tree x y i).mpr _) i le_rfl
  intro j hji
  have hj : j.val < t.val := lt_of_le_of_lt hji hi
  apply Fin.ext
  rw [← a.along t x j hj, ← a.along t y j hj, h x y hx hy]

/-- An older probe hits a given absolute depth only once per occurrence. -/
theorem previous (a b : ProbePath n R w k) (t : Fin k) (y : Ray w k) :
    Ray.OnePrefix t.val (fun x => ∃ u, a.addr t x = b.addr u y) := by
  apply a.one_at_address
  rintro x x' ⟨u, hu⟩ ⟨v, hv⟩
  have he : u = v := by
    apply Fin.ext
    have h₁ := congrArg Address.height hu
    have h₂ := congrArg Address.height hv
    rw [a.level, b.level] at h₁ h₂
    omega
  rw [hu, hv, he]

/-- A repeated address in one probe gives a strictly delayed triangular
condition. No independence between the two occurrences is needed. -/
theorem earlier (a b : ProbePath n R w k) (t : Fin k) :
    Ray.OnePrefix t.val (fun x => ∃ u < t, a.addr t x = b.addr u x) := by
  by_cases h : a.height < b.height
  · apply Ray.onePrefix_of_delayed a.tree b.tree (fun i => b.initial (a.height+i))
      (lag := b.height - a.height) (by omega)
    rintro x ⟨u, hut, he⟩ i hi
    have hlev := congrArg Address.height he
    rw [a.level, b.level] at hlev
    rw [← a.along t x i hi, he]
    unfold Ray.delayed
    split
    · rename_i hge
      let j : Fin k := ⟨i.val - (b.height - a.height), by omega⟩
      have hj : j.val < u.val := by unfold j; simp only; omega
      have hi' : a.height+i.val = b.height + j.val := by unfold j; simp only; omega
      rw [hi']
      exact b.along u x j hj
    · exact b.prior u x _ (by omega)
  · rintro x _ ⟨u,hut,he⟩
    have hlev := congrArg Address.height he
    rw [a.level, b.level] at hlev
    omega

/-- Reuse at t, either from one previous probe or from this probe itself. -/
def stale {m l : ℕ} (p : Fin l → ProbePath n R w k) (r : Fin m → Ray w k)
    (t : Fin k) (x : Ray w k) : Prop :=
  (∃ a b u j, (p a).addr t x = (p b).addr u (r j)) ∨
    ∃ a b u, u < t ∧ (p a).addr t x = (p b).addr u x

theorem stale_bound {m l : ℕ} (p : Fin l → ProbePath n R w k) (r : Fin m → Ray w k)
    (t : Fin k) {q : ℝ} (hq : 0 < q) (hw : ∀ i < k, q ≤ (w i : ℝ)) :
    uProb (stale p r t) ≤ ((m : ℝ) + 1) * l ^ 2 * (q⁻¹) ^ t.val := by
  let H (z : Option (Fin m) × Fin l × Fin l) (x : Ray w k) :=
    match z.1 with
    | none => ∃ u < t, (p z.2.1).addr t x = (p z.2.2).addr u x
    | some j => ∃ u, (p z.2.1).addr t x = (p z.2.2).addr u (r j)
  apply Ray.stale_prob H _ _ t.isLt.le hq (fun i hi => hw i (by omega))
  · rintro x (⟨a,b,u,j,he⟩ | ⟨a,b,u,hu,he⟩)
    · exact ⟨(some j,a,b), u,he⟩
    · exact ⟨(none,a,b), u,hu,he⟩
  · rintro ⟨_ | j,a,b⟩
    · exact earlier (p a) (p b) t
    · exact previous (p a) (p b) t (r j)

end ProbePath

namespace Forest

def Sparse (D D' : Forest n R) : Prop :=
  ∀ a b, D a ≠ D' a → D b ≠ D' b → a.height = b.height → a = b

theorem Sparse.onePrefix {D D' : Forest n R} (h : Sparse D D')
    {w : ℕ → ℕ} {k : ℕ} (a : ProbePath n R w k) (t : Fin k) :
    Ray.OnePrefix t.val (fun x => D (a.addr t x) ≠ D' (a.addr t x)) :=
  a.one_at_address t _ (fun x y hx hy => h _ _ hx hy (by rw [a.level, a.level]))

end Forest
end Caprace
