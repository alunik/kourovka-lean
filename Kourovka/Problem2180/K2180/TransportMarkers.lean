import K2180.Sparsify
import K2180.TransportGlue

/-! The markers, entrances and controllers have the same integer index.
The enumeration orders physical markers. The orientations of the original
sites are retained, including for a negatively oriented pair. -/
namespace K2180.Transport
open Set Local K2179.Recurrence
open K2179.Localized (Site shift shift_cancel chart)
noncomputable section

/-- The two guard cuts around each mark alternate in one chain. -/
structure GuardBand (t : ℤ → ℝ) (R : ℝ) (a : ℤ → ℝ) : Prop where
  left : ∀ i, t i - R ≤ a (2*i)
  right : ∀ i, a (2*i+1) ≤ t i + R
  inner : ∀ i, t i ∈ Ioo (a (2*i)) (a (2*i+1))

theorem int_index {Q : ℤ → Prop} (h : Syndetic Q) : Nonempty (ℤ ≃o Subtype Q) := by
  classical
  have ex : Nonempty (Subtype Q) := by
    obtain ⟨i,hi⟩ := h.exists_site
    exact ⟨⟨i,hi⟩⟩
  have top : NoMaxOrder (Subtype Q) := by
    constructor
    intro i
    obtain ⟨j,hj⟩ := h.has_next i.property
    exact ⟨⟨j,hj.2.1⟩,hj.2.2.1⟩
  have bot : NoMinOrder (Subtype Q) := by
    constructor
    intro i
    obtain ⟨j,hj⟩ := h.has_prev i.property
    exact ⟨⟨j,hj.1⟩,hj.2.2.1⟩
  letI := LinearLocallyFiniteOrder.succOrder (Subtype Q)
  letI := LinearLocallyFiniteOrder.predOrder (Subtype Q)
  exact ⟨orderIsoIntOfLinearSuccPredArch.symm⟩

theorem int_next {Q : ℤ → Prop} (e : ℤ ≃o Subtype Q) (i : ℤ) :
    Next Q (e i) (e (i+1)) := by
  refine ⟨(e i).property,(e (i+1)).property,e.strictMono (by omega),?_⟩
  intro y hy hz h
  obtain ⟨j,hj⟩ := e.surjective ⟨y,h⟩
  have l : i < j := e.lt_iff_lt.mp (by rw [hj]; exact hy)
  have r : j < i+1 := e.lt_iff_lt.mp (by rw [hj]; exact hz)
  omega

variable {C : Sites} {D : ℤ} {r : ℕ} (P : Local.Pair C D r)

def marking : P.U.T → Site := fun p => shift (-P.k) p

def grid (n : ℤ) : Prop := ∃ p : P.U.T, (marking P p).1 = n

theorem grid_frequent : Syndetic (grid P) := by
  obtain ⟨p,hp⟩ := P.U.nonempty
  let z := shift (-P.k) p
  have h : z ∈ shifted P.U.T (-P.k) := (mem_shifted _).mpr hp
  have rule := shifted_rule P.U.rule (-P.k)
  apply (copies (2*(-P.k).natAbs + P.U.radius) z).mono
  intro i hi
  have h' : (i,z.2) ∈ shifted P.U.T (-P.k) := (rule _ _ hi).mp h
  refine ⟨⟨shift (-(-P.k)) (i,z.2),h'⟩,?_⟩
  change (shift (-P.k) (shift (-(-P.k)) (i,z.2))).1 = i
  rw [shift_cancel]


theorem marking_wide (hk : 0 < P.k) (p q : P.U.T) (ne : p ≠ q) :
    (marking P p).1 + 8*P.k < (marking P q).1 ∨
      (marking P q).1 + 8*P.k < (marking P p).1 := by
  have h := P.wide _ p.property _ q.property (fun e => ne (Subtype.ext e))
  unfold marking
  have h₁ := shift_bound p (-P.k)
  have h₂ := shift_bound q (-P.k)
  omega

def indexOfMark (hk : 0 < P.k) : P.U.T ≃ Subtype (grid P) :=
  Equiv.ofBijective (fun p => ⟨(marking P p).1,p,rfl⟩) (by
    constructor
    · intro p q e
      have he : (marking P p).1 = (marking P q).1 := congrArg Subtype.val e
      by_contra ne
      have h := marking_wide P hk p q ne
      omega
    rintro ⟨x,p,hp⟩
    exact ⟨p,Subtype.ext hp⟩)

def controller : P.U.T ≃ P.V.T where
  toFun p := ⟨shift P.k p,by rw [P.offset]; exact (mem_shifted P.k).mpr p.property⟩
  invFun q := ⟨shift (-P.k) q,(Set.ext_iff.mp P.offset q).mp q.property⟩
  left_inv p := Subtype.ext (by
    change shift (-P.k) (shift P.k p) = p
    simpa using shift_cancel p (-P.k))
  right_inv q := Subtype.ext (shift_cancel q P.k)

structure Markers where
  u : ℤ ≃ P.U.T
  bound : ℤ
  bound_pos : 0 < bound
  positive : 0 < P.k
  apart : ∀ i, (marking P (u i)).1 + 8*P.k < (marking P (u (i+1))).1
  size : ∀ i, (marking P (u (i+1))).1 ≤ (marking P (u i)).1 + bound

theorem markers (hk : 0 < P.k) : Nonempty (Markers P) := by
  obtain ⟨e⟩ := int_index (grid_frequent P)
  obtain ⟨B,hB,he⟩ := (grid_frequent P).bounded_gaps
  let u := e.toEquiv.trans (indexOfMark P hk).symm
  have mark (i : ℤ) : (marking P (u i)).1 = (e i).val :=
    congrArg Subtype.val ((indexOfMark P hk).apply_symm_apply (e i))
  refine ⟨⟨u,B,hB,hk,?_,?_⟩⟩
  · intro i
    have h := marking_wide P hk (u i) (u (i+1)) (u.injective.ne (by omega))
    have hlt := (int_next e i).2.2.1
    rw [mark,mark] at h ⊢
    omega
  intro i
  rw [mark,mark]
  exact he _ _ (int_next e i)

#print axioms markers


namespace Markers
variable {P : Local.Pair C D r} (M : Markers P)

def v : ℤ ≃ P.V.T := M.u.trans (controller P)

def mark (i : ℤ) : Site := marking P (M.u i)
def pos (i : ℤ) : ℤ := (M.mark i).1
def dir (i : ℤ) : Bool := (M.mark i).2
def t (i : ℤ) : ℝ := M.pos i
def working : ℤ := 20 * (P.k + M.bound + 10)

/-- The gap indexed by i has right endpoint i. Its midpoint on the
doubled grid determines whether to store it at the right endpoint. -/
def tag (i : ℤ) : Bool := ternary (M.pos (i-1) + M.pos i)

theorem at_u (i : ℤ) : M.mark i = shift (-P.k) (M.u i) := rfl
theorem at_v (i : ℤ) : (M.v i : Site) = shift P.k (M.u i) := rfl
theorem sparse (i : ℤ) : M.pos i + 8*P.k < M.pos (i+1) := M.apart i
theorem gap (i : ℤ) : M.pos (i+1) ≤ M.pos i + M.bound := M.size i
theorem work_pos : 0 < M.working := by
  unfold working
  have := M.positive
  have := M.bound_pos
  omega

theorem increasing : StrictMono M.pos := by
  apply strictMono_int_of_lt_succ
  intro i
  have := M.sparse i
  have := M.positive
  omega

theorem covers (n : ℤ) : grid P n ↔ ∃ i, M.pos i = n := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨i,rfl⟩ := M.u.surjective p
    exact ⟨i,hp⟩
  exact fun ⟨i,hi⟩ => ⟨M.u i,hi⟩

end Markers


namespace Markers
variable {P : Local.Pair C D r} (M : Markers P)

theorem chain : Chain M.t := by
  obtain ⟨B,hB,freq⟩ := grid_frequent P
  apply Chain.of_bounds
  · intro i j h
    unfold t
    exact_mod_cast M.increasing h
  · intro x
    obtain ⟨n,_,hn,hs⟩ := freq (⌊x⌋ - B)
    obtain ⟨i,rfl⟩ := (M.covers n).mp hs
    refine ⟨i,le_trans ?_ (Int.floor_le x)⟩
    unfold t
    exact_mod_cast (show M.pos i ≤ ⌊x⌋ by omega)
  intro x
  obtain ⟨n,hn,_,hs⟩ := freq ⌈x⌉
  obtain ⟨i,rfl⟩ := (M.covers n).mp hs
  refine ⟨i,le_trans (Int.le_ceil x) ?_⟩
  unfold t
  exact_mod_cast hn

theorem spacing (i : ℤ) : 8 * (P.k : ℝ) < M.t (i+1) - M.t i := by
  apply lt_sub_iff_add_lt.mpr
  rw [add_comm]
  unfold t
  exact_mod_cast M.sparse i

theorem length (i : ℤ) : M.t (i+1) - M.t i ≤ (M.bound : ℝ) := by
  apply sub_le_iff_le_add.mpr
  rw [add_comm (M.bound : ℝ)]
  unfold t
  exact_mod_cast M.gap i

end Markers

#print axioms Markers.chain

end
end K2180.Transport
