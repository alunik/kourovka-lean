import K2179.Prepared

/-! Stage changes. Independent replacement of each old parameter by a
one-call family of its new parent parameter realizes an inclusion of the
actual sets of marked tuples. Oppositely oriented children are reflected. -/
namespace K2179.Stages
open K2179.Recurrence K2179.Selectors K2179.Units
open K2179.Letters (Letter)
noncomputable section

def invert (q : Parameter) : Parameter := ⟨Split.reversePair q.val,Split.reversePair_valid q.property⟩

theorem invert_invert (q : Parameter) : invert (invert q) = q := by
  apply Subtype.ext
  funext b x
  change Split.mirror (Split.mirror (q.val b (Split.mirror (Split.mirror x)))) = _
  rw [Split.mirror_mirror,Split.mirror_mirror]

def applyLetter (l : Letter) (q : Parameter) : Parameter :=
  ⟨l.F q.val,l.ok.family.valid _ q.property⟩

def substLetter (l f : Letter) : Letter := ⟨_,l.ok.substitute f.ok⟩

def typed (q : Parameter) (b : Bool) := oriented b q.property

theorem reverse_typed (l : Letter) (q : Parameter) (b : Bool) :
    typed (applyLetter (Frozen.reverse l) q) (!b) = typed (applyLetter l (invert q)) b := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  cases b
  · rfl
  · change Split.mirror (Split.mirror
      (l.F (Split.reversePair q.val) false (Split.mirror (Split.mirror x)))) = _
    rw [Split.mirror_mirror,Split.mirror_mirror]
    rfl

structure Change where
  parent : ℤ → ℤ
  fill : ℤ → Letter

namespace Change
variable (B : Change)

def pos (m : ℤ) := ternary (B.parent m)
def matching (m : ℤ) := decide (ternary m = B.pos m)

def old (q : Values) : Values := fun m =>
  applyLetter (B.fill m) (if B.matching m then q (B.parent m) else invert (q (B.parent m)))

def next (G : Grid) : Grid where
  tile n := B.parent (G.tile n)
  pos n := B.pos (G.tile n)
  letter n := let L := substLetter (G.letter n) (B.fill (G.tile n))
              if B.matching (G.tile n) then L else Frozen.reverse L

variable {G : Grid} {P : ℤ → Prop} {r R : ℕ}

theorem agrees (t : Tiling G P r R) (q : Values) :
    (B.next G).maps q = G.maps (B.old q) := by
  funext n
  let m := G.tile n
  let L := substLetter (G.letter n) (B.fill m)
  let p := q (B.parent m)
  change typed (applyLetter (if B.matching m then L else Frozen.reverse L) p) (B.pos m) =
    typed (applyLetter L (if B.matching m then p else invert p)) (G.pos n)
  rw [t.direction]
  change _ = typed _ (ternary m)
  by_cases e : ternary m = B.pos m
  · have h : B.matching m = true := decide_eq_true e
    rw [ite_eq_left h,ite_eq_left h,e]
  · have h : ¬ B.matching m = true := fun he => e (of_decide_eq_true he)
    have hh : B.pos m = !(ternary m) := by revert e; cases ternary m <;> cases B.pos m <;> simp
    rw [ite_eq_right h,ite_eq_right h,hh]
    exact reverse_typed L p _

theorem tuple_eq (A : Alphabet) (t : Tiling G P r R) (q : Values) :
    A.tuple (B.next G) q = A.tuple G (B.old q) := by
  have e : (B.next G).extra q = G.extra (B.old q) := congrArg line (B.agrees t q)
  funext i
  unfold Alphabet.tuple
  rw [e]

theorem subset (A : Alphabet) (t : Tiling G P r R) :
    A.stage (B.next G) ⊆ A.stage G := by
  rintro _ ⟨q,rfl⟩
  exact ⟨B.old q,(B.tuple_eq A t q).symm⟩

def Live (m : ℤ) : Prop :=
  ∃ u v, ∀ q x, (B.fill m).F q false (Sep.front u x) = Sep.front v (q false x)

theorem mark {m : ℤ} (h : Marked G m) (hp : ternary m = B.pos m)
    (live : B.Live m) : Marked (B.next G) (B.parent m) := by
  obtain ⟨n,u,v,e,hu,hv,h⟩ := h
  obtain ⟨a,b,write⟩ := live
  refine ⟨n,u ++ a,v ++ b,congrArg B.parent e,hu.append _,hv.append _,?_⟩
  intro q x
  have he : B.matching (G.tile n) = true := by rw [e]; exact decide_eq_true hp
  change (if B.matching (G.tile n) then substLetter _ _ else _).F q false _ = _
  rw [ite_eq_left he]
  change (G.letter n).F ((B.fill (G.tile n)).F q) false _ = _
  rw [Sep.front_append,Sep.front_append,h,e,write]

/-- Local compatibility of a chosen filling and its coarsened cut set. -/
structure Compatible (G : Grid) (Q : ℤ → Prop) (s : ℕ) : Prop where
  cuts : Cuts ternary Q s
  groups : ∀ n, ∃ d, Next Q (B.parent (G.tile n)-d) (B.parent (G.tile n)+d) ∧
    B.parent (G.tile n)-d ≤ 2*n ∧ 2*n+2 ≤ B.parent (G.tile n)+d
  rule : ∃ k, ∀ n m, word ternary k (occurs (B.next G) n) = word ternary k (occurs (B.next G) m) →
    G.letter n = G.letter m ∧ B.fill (G.tile n) = B.fill (G.tile m) ∧
      B.matching (G.tile n) = B.matching (G.tile m)
  active : ∀ a, Midpoint Q a → ∃ m, Marked G m ∧ B.parent m = a ∧
    ternary m = B.pos m ∧ B.Live m

theorem good {Q : ℤ → Prop} {s : ℕ} (h : B.Compatible G Q s) : Good (B.next G) := by
  obtain ⟨k,hk⟩ := h.rule
  refine ⟨Q,s,k,h.cuts,h.groups,fun _ => rfl,?_,?_⟩
  · intro n m e
    obtain ⟨a,b,c⟩ := hk n m e
    simp only [next,a,b,c]
  · intro a ha
    obtain ⟨m,hm,rfl,hp,live⟩ := h.active a ha
    exact B.mark hm hp live

end Change
#print axioms Change.good
#print axioms Change.subset
end
end K2179.Stages
