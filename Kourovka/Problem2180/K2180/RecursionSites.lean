import K2180.RecursionFree

/-! The coordinate formulas on translated and reflected sites. -/
namespace K2180.Recursion.Child
open Local Arena Set
open K2179.Localized (Site chart)
noncomputable section

def relay (p q : Site) (y : ℝ) : ℝ :=
  if p.2 = q.2 then y + ((q.1 : ℝ) - p.1) else ((q.1 : ℝ) + p.1) - y

theorem relay_chart (p q : Site) (x : ℝ) :
    relay p q (chart p x) = chart q x := by
  rcases p with ⟨m,_|_⟩ <;> rcases q with ⟨n,_|_⟩ <;> simp [relay,chart] <;> ring

theorem relay_map (L : Cover) (p q : Site) : L.maps (relay p q) (relay p q) := by
  by_cases e : p.2 = q.2
  · have h : relay p q = fun x => x + ((↑(2*(q.1-p.1) : ℤ)) : ℝ)/2 := by
      ext x
      simp [relay,e]
    rw [h]
    exact L.shifts _
  have h : relay p q = fun x => ((↑(2*(q.1+p.1) : ℤ)) : ℝ)/2 - x := by
    ext x
    simp [relay,e]
  rw [h]
  exact L.flips _

theorem normalized {I J e f : Chart} {r : ℝ → ℝ}
    (hr : ∀ x, r (I x) = J x) :
    (∀ x, r (I (e x)) = J (f x)) ↔ e = f := by
  constructor
  · intro h
    have g : e.fn = f.fn := funext (fun x => J.inj ((hr _).symm.trans (h x)))
    cases e
    cases f
    cases g
    rfl
  · rintro rfl x
    exact hr _

theorem normalized_ranges {δ ν : Type} {I J : Chart} {r : ℝ → ℝ}
    {e : δ → Chart} {f : ν → Chart}
    (hr : ∀ x, r (I x) = J x)
    (h₁ : ∀ i, ∃ j, ∀ x, r (I (e i x)) = J (f j x))
    (h₂ : ∀ j, ∃ i, ∀ x, r (I (e i x)) = J (f j x)) :
    range e = range f := by
  ext c
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h₁ i
    exact ⟨j,((normalized hr).mp hj).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := h₂ j
    exact ⟨i,(normalized hr).mp hi⟩

variable {A : Base.Alphabet} {C U : Sites} {α δ : Type}
    {z z' : State A C α} {s : U.T ⊆ C.T}
namespace Normal
variable (B : Normal z s δ)

def input (p : U.T) : Chart := (pose p).comp (z.port.comp B.D)
def output (p : U.T) : Chart := (pose p).comp (z.port.comp B.F)

theorem move_input (p q : U.T) (x : ℝ) :
    relay p q (B.input p x) = B.input q x := relay_chart p q _

theorem move_output (p q : U.T) (x : ℝ) :
    relay p q (B.output p x) = B.output q x := relay_chart p q _

theorem move_calls (p q : U.T) (j : δ) (x : ℝ) :
    relay p q (B.input p (B.e j x)) = B.input q (B.e j x) ∧
    relay p q (B.output p (B.e j x)) = B.output q (B.e j x) :=
  ⟨B.move_input p q _,B.move_output p q _⟩

theorem move_free (p q : U.T) (x : ℝ) :
    relay p q (B.input p (B.ℓ x)) = B.input q (B.ℓ x) ∧
    relay p q (B.output p (B.ℓ x)) = B.output q (B.ℓ x) :=
  ⟨B.move_input p q _,B.move_output p q _⟩

variable {w : Word A.d}

theorem read_calls (hw : z.read w) (p : U.T) (k : δ) (x : ℝ) :
    eval z.m.s w (B.input p (B.e k x)) = B.output p (B.e k (B.q p x)) := by
  change eval z.m.s w (chart p (z.port (B.D (B.e k x)))) = _
  rw [B.access_on hw,(B.sol p).call]
  rfl

theorem read_free (hw : z.read w) (p : U.T) (x : ℝ) :
    eval z.m.s w (B.input p (B.ℓ x)) = B.output p (B.ℓ (B.r p x)) := by
  change eval z.m.s w (chart p (z.port (B.D (B.ℓ x)))) = _
  rw [B.access_on hw,(B.sol p).terminal ()]
  rfl

theorem read_paths (hw : z.read w) (p : U.T) (k : List δ) (x : ℝ) :
    eval z.m.s w (B.input p (B.path k x)) = B.output p (B.path k (B.r p x)) := by
  refine (B.access_on hw p _).trans ?_
  exact congrArg (B.output p) ((B.sol p).at_slot k () x)

variable {B} {B' : Normal z' s δ} {L : Cover}

theorem Above.input (h : Above B B' L) (p : U.T) : L.maps (B.input p) (B'.input p) := by
  have k := L.comp (pose_map L p) (L.comp h.old.macro_map h.entry)
  exact k

theorem Above.output (h : Above B B' L) (p : U.T) : L.maps (B.output p) (B'.output p) := by
  have k := L.comp (pose_map L p) (L.comp h.old.macro_map h.exit)
  exact k

end Normal
#print axioms normalized_ranges
#print axioms Normal.read_paths
end
end K2180.Recursion.Child
