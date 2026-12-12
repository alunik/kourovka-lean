import K1252.FiberSeparated
import K1252.Test

/-! For a short stabilizing word, an isolated loop permits only a power of
one letter. Otherwise reading the word on a separated tree shortens it. -/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber.Tree

variable {D ι : Type} [LinearOrder D] {X : ι → Perm D} {p : D} (R : Tree X p)

def Potential (P : D → FreeGroup R.Basis) :=
  ∀ e : R.Basis, e.val.1 ≠ dst X e.val →
    P e.val.1 * FreeGroup.of e = P (dst X e.val)

theorem exists_potential (hr : AtMostTwo R.Basis) (hn : R.NoParallel) :
    ∃ P, R.Potential P := by
  classical
  by_cases he : ∃ e : R.Basis, e.val.1 ≠ dst X e.val
  case neg => exact ⟨fun _ => 1, fun e h => (he ⟨e,h⟩).elim⟩
  obtain ⟨a,ha⟩ := he
  let P : D → FreeGroup R.Basis := fun q =>
    if q = dst X a.val then FreeGroup.of a else 1
  have hP : P a.val.1 * FreeGroup.of a = P (dst X a.val) := by simp [P,ha]
  by_cases hf : ∃ b : R.Basis, b.val.1 ≠ dst X b.val ∧ a ≠ b
  case neg =>
    refine ⟨P,?_⟩
    intro e h
    have ae : a = e := by by_contra n; exact hf ⟨e,h,n⟩
    rwa [← ae]
  obtain ⟨b,hb,ab⟩ := hf
  have ends : (a.val.1 ≠ b.val.1 ∧ dst X a.val ≠ b.val.1) ∨
      (a.val.1 ≠ dst X b.val ∧ dst X a.val ≠ dst X b.val) := by
    by_contra h
    have j : Joins X a.val.1 (dst X a.val) b.val := by unfold Joins; grind
    exact ab (Subtype.ext (hn _ _ _ _ ha (Or.inl ⟨rfl,rfl⟩) j a.property b.property))
  have suff (Q : D → FreeGroup R.Basis)
      (e : Q a.val.1 * FreeGroup.of a = Q (dst X a.val))
      (f : Q b.val.1 * FreeGroup.of b = Q (dst X b.val)) : R.Potential Q := by
    intro c _
    by_cases ac : a = c
    · rwa [← ac]
    · rwa [← hr a b c ab ac]
  rcases ends with ⟨h,k⟩ | ⟨h,k⟩
  · let Q := fun q => if q = b.val.1 then P (dst X b.val) * (FreeGroup.of b)⁻¹ else P q
    exact ⟨Q,suff Q (by simp [Q,h,k,hP]) (by simp [Q,hb.symm])⟩
  · let Q := fun q => if q = dst X b.val then P b.val.1 * FreeGroup.of b else P q
    exact ⟨Q,suff Q (by simp [Q,h,k,hP]) (by simp [Q,hb])⟩

def LoopAt (b : R.Basis) (v : D) := b.val.1 = v ∧ dst X b.val = v
def NoLoop (v : D) := ∀ b, ¬ R.LoopAt b v

/-- A word traversing only complementary edges. At a loop the word is a
power, and away from loops it transports the potential. -/
def Trace (P : D → FreeGroup R.Basis) (v u : D) (z : FreeGroup R.Basis) :=
  (∀ b, R.LoopAt b v → u = v ∧ ∃ k : ℤ, z = FreeGroup.of b ^ k) ∧
    (R.NoLoop v → R.NoLoop u ∧ P v * z = P u)

variable {P : D → FreeGroup R.Basis} {v u r : D} {z t : FreeGroup R.Basis}

theorem trace_one (P : D → FreeGroup R.Basis) (v : D) : R.Trace P v v 1 :=
  ⟨fun _ _ => ⟨rfl,0,by simp⟩, fun h => ⟨h,mul_one _⟩⟩

theorem trace_mul (h : R.Trace P v u z) (k : R.Trace P u r t) :
    R.Trace P v r (z * t) := by
  constructor
  · intro b hb
    obtain ⟨eq,i,hi⟩ := h.1 b hb
    subst u
    obtain ⟨eq,j,hj⟩ := k.1 b hb
    exact ⟨eq,i+j,by rw [hi,hj,zpow_add]⟩
  · intro hv
    obtain ⟨hu,hz⟩ := h.2 hv
    obtain ⟨hr,ht⟩ := k.2 hu
    exact ⟨hr,by rw [← mul_assoc,hz,ht]⟩

theorem nonloop_endpoints (hs : R.LoopsIsolated) (a : R.Basis)
    (ha : a.val.1 ≠ dst X a.val) : R.NoLoop a.val.1 ∧ R.NoLoop (dst X a.val) := by
  constructor
  · rintro b ⟨s,d⟩
    have eq : b.val = a.val := hs _ _ _ _ s d (Or.inl ⟨rfl,rfl⟩) a.property
    exact ha (by rw [eq] at d; exact d.symm)
  · rintro b ⟨s,d⟩
    have eq : b.val = a.val := hs _ _ _ _ s d (Or.inr ⟨rfl,rfl⟩) a.property
    exact ha (by rw [eq] at s; exact s)

theorem trace_loop (hs : R.LoopsIsolated) (a : R.Basis) (h : R.LoopAt a v)
    (k : ℤ) : R.Trace P v v (FreeGroup.of a ^ k) := by
  constructor
  · intro b hb
    have ab : a = b := Subtype.ext
      (hs v v _ _ h.1 h.2 (Or.inl hb) b.property)
    exact ⟨rfl,k,by rw [ab]⟩
  · exact fun hv => (hv a h).elim

theorem trace_letters (hs : R.LoopsIsolated) (hp : R.Potential P) (a : R.Basis) :
    R.Trace P a.val.1 (dst X a.val) (FreeGroup.of a) ∧
    R.Trace P (dst X a.val) a.val.1 (FreeGroup.of a)⁻¹ := by
  by_cases he : a.val.1 = dst X a.val
  · have h : R.LoopAt a a.val.1 := ⟨rfl,he.symm⟩
    rw [← he]
    constructor
    · simpa only [zpow_one] using R.trace_loop (P := P) hs a h 1
    · simpa only [zpow_neg_one] using R.trace_loop (P := P) hs a h (-1)
  obtain ⟨hv,hu⟩ := R.nonloop_endpoints hs a he
  exact ⟨⟨fun b hb => (hv b hb).elim, fun _ => ⟨hu,hp a he⟩⟩,
         ⟨fun b hb => (hu b hb).elim, fun _ => ⟨hv,by rw [← hp a he, mul_inv_cancel_right]⟩⟩⟩

private theorem wlen_one' {α : Type} : wlen (1 : FreeGroup α) = 0 := by
  classical
  unfold wlen
  exact FreeGroup.norm_one

private theorem wlen_mul' {α : Type} (x y : FreeGroup α) :
    wlen (x*y) ≤ wlen x + wlen y := by
  classical
  unfold wlen
  exact FreeGroup.norm_mul_le _ _

/-- A length estimate on a path, recording what equality would require. -/
def Cost (v u : D) (z : FreeGroup R.Basis) (n : ℕ) :=
  wlen z ≤ n ∧ (wlen z = n → R.LoopsIsolated → ∀ P, R.Potential P → R.Trace P v u z)

theorem cost_mul {m n : ℕ} (h : R.Cost v u z m) (k : R.Cost u r t n) :
    R.Cost v r (z*t) (m+n) := by
  have ha := wlen_mul' z t
  have hb := h.1
  have hc := k.1
  refine ⟨by omega, ?_⟩
  intro e hs P hp
  exact R.trace_mul (h.2 (by omega) hs P hp) (k.2 (by omega) hs P hp)

theorem cost_edge (e : D × ι) :
    R.Cost e.1 (dst X e) (R.extend FreeGroup.of e) 1 ∧
    R.Cost (dst X e) e.1 (R.extend FreeGroup.of e)⁻¹ 1 := by
  by_cases he : R.OnTree e
  · rw [R.extend_on _ he]
    simp [Cost,wlen_one']
  · let a : R.Basis := ⟨e,he⟩
    rw [show R.extend FreeGroup.of e = FreeGroup.of a from R.extend_off _ a]
    exact ⟨⟨by simp, fun _ hs P hp => (R.trace_letters hs hp a).1⟩,
           ⟨by simp, fun _ hs P hp => (R.trace_letters hs hp a).2⟩⟩

theorem cost_single (v : D) (a : ι × Bool) :
    R.Cost v (walk X v (FreeGroup.mk [a])) (R.read v (FreeGroup.mk [a])) 1 := by
  rcases a with ⟨i,_|_⟩
  · change R.Cost v (walk X v (FreeGroup.of i)⁻¹) (R.read v (FreeGroup.of i)⁻¹) 1
    rw [read, along_inv, along_of]
    have h := (R.cost_edge (walk X v (FreeGroup.of i)⁻¹,i)).2
    have e : dst X (walk X v (FreeGroup.of i)⁻¹,i) = v := by
      change act (walk X v (FreeGroup.of i)⁻¹) (X i) = v
      rw [← walk_of, walk_cancel']
    rwa [e] at h
  · change R.Cost v (walk X v (FreeGroup.of i)) (R.read v (FreeGroup.of i)) 1
    rw [walk_of, read, along_of]
    exact (R.cost_edge (v,i)).1

theorem cost_mk (v : D) (l : List (ι × Bool)) :
    R.Cost v (walk X v (FreeGroup.mk l)) (R.read v (FreeGroup.mk l)) l.length := by
  induction l generalizing v with
  | nil =>
    change R.Cost v (walk X v 1) (R.read v 1) 0
    rw [walk_one, read, along_one]
    exact ⟨wlen_one'.le, fun _ _ P _ => R.trace_one P v⟩
  | cons a l ih =>
    have he : FreeGroup.mk (a :: l) = FreeGroup.mk [a] * FreeGroup.mk l := rfl
    rw [he,walk_mul,read,along_mul,List.length_cons, Nat.add_comm]
    exact R.cost_mul (R.cost_single v a) (ih _)

theorem cost_read (v : D) (w : FreeGroup ι) :
    R.Cost v (walk X v w) (R.read v w) (wlen w) := by
  let : DecidableEq ι := Classical.decEq ι
  have h := R.cost_mk v w.toWord
  rw [FreeGroup.mk_toWord] at h
  exact h

theorem read_length_le (v : D) (w : FreeGroup ι) :
    wlen (R.read v w) ≤ wlen w := (R.cost_read v w).1

theorem read_shorter (hr : AtMostTwo R.Basis) (hn : R.NoParallel)
    (hs : R.LoopsIsolated) (M : ℕ) (v : D) (w : FreeGroup ι)
    (hv : walk X v w = v) (hw : wlen w ≤ M+1) :
    wlen (R.read v w) ≤ M ∨ ∃ b : R.Basis, ∃ k : ℤ, R.read v w = FreeGroup.of b ^ k := by
  obtain ⟨P,hp⟩ := R.exists_potential hr hn
  obtain ⟨hz,he⟩ := R.cost_read v w
  by_cases h : wlen (R.read v w) ≤ M
  · exact Or.inl h
  have ht := he (by omega) hs P hp
  rw [hv] at ht
  by_cases hb : ∃ b, R.LoopAt b v
  · obtain ⟨b,loop⟩ := hb
    exact Or.inr ⟨b,(ht.1 b loop).2⟩
  · have e := (ht.2 (fun b h => hb ⟨b,h⟩)).2
    have eq : R.read v w = 1 := mul_left_cancel (e.trans (mul_one _).symm)
    exact Or.inl (by rw [eq,wlen_one']; exact Nat.zero_le _)

/-- All these bounds can be obtained simultaneously with the same tree. -/
theorem exists_short_read (hi : AtMostTwo ι) (hr : AtMostTwo R.Basis)
    (hn : ∀ v, ∃ i, act v (X i) ≠ v) :
    ∃ U : Tree X p, ∀ M v w, walk X v w = v → wlen w ≤ M+1 →
      wlen (U.read v w) ≤ M ∨ ∃ b : U.Basis, ∃ k : ℤ, U.read v w = FreeGroup.of b ^ k := by
  obtain ⟨U,np,ls⟩ := R.exists_separated hi hr hn
  obtain ⟨e⟩ := R.basisEquiv U
  exact ⟨U, U.read_shorter (hr.transfer e) np ls⟩

end K1252.Fiber.Tree
