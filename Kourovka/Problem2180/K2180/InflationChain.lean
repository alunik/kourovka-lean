import K2180.InflationCloud

/-! A dense chain on which the signed group acts. Each sampled
basepoint has two rational copies, with opposite orientations. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Sheets

def twist : Bool → ℚ → ℚ
  | false, t => t
  | true, t => -t

theorem twist_twice (b : Bool) (r : ℚ) : twist b (twist b r) = r := by
  cases b <;> simp [twist]

variable {G : Subgroup Perm}
namespace Cocycle
variable (C : Cocycle G)

def step (g : G) (p : Head) (t : ℚ) :=
  twist (move g p).2 (C.u g p (twist p.2 t))

theorem step_one (p : Head) (t : ℚ) : C.step 1 p t = t := by
  rw [step,move_one,C.unit]
  exact twist_twice _ _

theorem step_mul (s : SignedGroup G) (g h : G) (p : Head) (t : ℚ) :
    C.step (g*h) p t = C.step g (move h p) (C.step h p t) := by
  unfold step
  rw [move_mul s,C.prod,twist_twice]; rfl

theorem step_mono {g : G} (hg : pos g) (p : Head) : StrictMono (C.step g p) := by
  intro x y h
  unfold step move
  rw [rev_pos hg]
  cases p.2
  · exact (C.u _ _).strictMono h
  · exact neg_lt_neg ((C.u _ _).strictMono (neg_lt_neg h))

theorem step_anti {g : G} (hg : neg g) (p : Head) : StrictAnti (C.step g p) := by
  intro x y h
  unfold step move
  rw [rev_neg hg]
  cases p.2
  · exact neg_lt_neg ((C.u _ _).strictMono h)
  · exact (C.u _ _).strictMono (neg_lt_neg h)

theorem step_eq (s : SignedGroup G) {g : G} {p : Head} (h : LocalId g p.1) (t : ℚ) :
    C.step g p t = t := by
  unfold step
  rw [local_move s h,C.local_id h]
  exact twist_twice _ _

end Cocycle

namespace Cloud
variable (A : Cloud G)

abbrev Spot := A.E ×ₗ (Bool ×ₗ ℚ)
def pt (x : A.E) (b : Bool) (t : ℚ) : A.Spot := toLex (x,toLex (b,t))
def base (p : A.Spot) : A.E := (ofLex p).1
def side (p : A.Spot) : Bool := (ofLex (ofLex p).2).1
def tail (p : A.Spot) : ℚ := (ofLex (ofLex p).2).2
def down (p : A.Spot) : ℝ := (A.base p).val

theorem decom (p : A.Spot) : ∃ x b t, p = A.pt x b t := ⟨A.base p,A.side p,A.tail p,rfl⟩
theorem down_pt (x : A.E) (b : Bool) (t : ℚ) : A.down (A.pt x b t) = x.val := rfl

theorem lt_iff {x y : A.E} {a b : Bool} {t u : ℚ} :
    A.pt x a t < A.pt y b u ↔ x.val < y.val ∨ x = y ∧ (a < b ∨ a = b ∧ t < u) := by
  simp only [pt,Prod.Lex.toLex_lt_toLex]
  rfl

theorem under {x y : A.E} (h : x.val < y.val) {a b : Bool} {t u : ℚ} :
    A.pt x a t < A.pt y b u := A.lt_iff.mpr (.inl h)

theorem lower (x : A.E) (t u : ℚ) : A.pt x false t < A.pt x true u :=
  A.lt_iff.mpr (.inr ⟨rfl,.inl (by decide)⟩)

theorem strict (x : A.E) (a : Bool) : StrictMono (A.pt x a) :=
  fun _ _ h => A.lt_iff.mpr (.inr ⟨rfl,.inr ⟨rfl,h⟩⟩)

theorem down_mono : Monotone A.down := by
  intro p q h
  exact Prod.Lex.monotone_fst p q h

theorem down_hits : Hits A.down := by
  intro a b h
  obtain ⟨x,hx⟩ := A.hits a b h
  exact ⟨A.pt x false 0,hx⟩

instance inhabited : Nonempty A.Spot := by
  obtain ⟨x,_⟩ := A.hits 0 1 zero_lt_one
  exact ⟨A.pt x false 0⟩

def transport (g : G) (x : A.E) : A.E := ⟨g.val x.val,A.stable g x.2⟩

variable (C : Cocycle G)

def send (g : G) (p : A.Spot) : A.Spot :=
  A.pt (A.transport g (A.base p)) (rev g ^^ A.side p)
    (C.step g (A.down p,A.side p) (A.tail p))

theorem send_pt (g : G) (x : A.E) (b : Bool) (t : ℚ) :
    A.send C g (A.pt x b t) =
      A.pt (A.transport g x) (rev g ^^ b) (C.step g (x.val,b) t) := rfl

theorem send_down (g : G) (p : A.Spot) : A.down (A.send C g p) = g.val (A.down p) := rfl

theorem send_one (p : A.Spot) : A.send C 1 p = p := by
  obtain ⟨x,b,t,rfl⟩ := A.decom p
  rw [send_pt,C.step_one,rev_one]
  cases b <;> rfl

theorem send_mul (s : SignedGroup G) (g h : G) (p : A.Spot) :
    A.send C (g*h) p = A.send C g (A.send C h p) := by
  obtain ⟨x,b,t,rfl⟩ := A.decom p
  rw [send_pt,send_pt,send_pt,C.step_mul s,rev_mul s]
  have he : ((rev g ^^ rev h) ^^ b) = (rev g ^^ (rev h ^^ b)) := by
    cases rev g <;> cases rev h <;> cases b <;> rfl
  rw [he]
  rfl

theorem send_mono {g : G} (hg : pos g) : StrictMono (A.send C g) := by
  intro p q h
  obtain ⟨x,a,t,rfl⟩ := A.decom p
  obtain ⟨y,b,u,rfl⟩ := A.decom q
  rw [send_pt,send_pt,rev_pos hg]
  simp only [Bool.false_xor]
  rcases A.lt_iff.mp h with l|⟨rfl,l|⟨rfl,l⟩⟩
  · exact A.under (hg l)
  · exact A.lt_iff.mpr (.inr ⟨rfl,.inl l⟩)
  · exact A.strict _ _ (C.step_mono hg _ l)

theorem send_anti {g : G} (hg : neg g) : StrictAnti (A.send C g) := by
  intro p q h
  obtain ⟨x,a,t,rfl⟩ := A.decom p
  obtain ⟨y,b,u,rfl⟩ := A.decom q
  rw [send_pt,send_pt,rev_neg hg]
  rcases A.lt_iff.mp h with l|⟨rfl,l|⟨rfl,l⟩⟩
  · exact A.under (hg l)
  · have h' : (true ^^ b) < (true ^^ a) := by cases a <;> cases b <;> simp_all
    exact A.lt_iff.mpr (.inr ⟨rfl,.inl h'⟩)
  · exact A.strict _ _ (C.step_anti hg _ l)

theorem send_local (s : SignedGroup G) {g : G} {p : A.Spot} (h : LocalId g (A.down p)) :
    A.send C g p = p := by
  obtain ⟨x,b,t,rfl⟩ := A.decom p
  have hu : LocalId g (x.val,b).1 := h
  have he := local_move s (p := (x.val,b)) hu
  have hx : A.transport g x = x := Subtype.ext (congrArg Prod.fst he)
  have hb : (rev g ^^ b) = b := congrArg Prod.snd he
  rw [send_pt,hx,hb,C.step_eq s hu]

def perm (s : SignedGroup G) (g : G) : Equiv.Perm A.Spot where
  toFun := A.send C g
  invFun := A.send C g⁻¹
  left_inv p := by rw [← send_mul _ _ s,inv_mul_cancel,send_one]
  right_inv p := by rw [← send_mul _ _ s,mul_inv_cancel,send_one]

theorem signed (s : SignedGroup G) (g : G) :
    StrictMono (A.perm C s g) ∨ StrictAnti (A.perm C s g) :=
  (s g).imp (A.send_mono C) (A.send_anti C)

def inc (s : SignedGroup G) {g : G} (hg : pos g) : A.Spot ≃o A.Spot where
  toEquiv := A.perm C s g
  map_rel_iff' := (A.send_mono C hg).le_iff_le

theorem inc_send (s : SignedGroup G) {g : G} (hg : pos g) (t : A.Spot) :
    A.inc C s hg t = A.send C g t := rfl

end Cloud
#print axioms Cloud.signed
#print axioms Cloud.send_local
end K2180.Inflation
