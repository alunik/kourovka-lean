import K2180.InflationDisplay
import K2180.Restrict
import K2180.GenericTemplate

/-! Selecting the two site families and inserting one generic source chart.
The accumulated state at the end remains a state of the old stage. -/

noncomputable section
namespace K2180.Arena
open History Set Local Ports Generic
open K2179.Recurrence K2179.Selectors
open scoped Classical

variable {A : Base.Alphabet} {U C : Sites} {α : Type} {L : Cover}
  {B : Stage A} {z : State A B.C B.α} {w : Word A.d}

structure Entrance (B : Stage A) (z : State A B.C B.α) (w : Word A.d) where
  H : ℝ
  hH : 0 < H
  witness : K2179.Barriers.Witnesses (signed z.m.s) w H
  witnessRef : K2179.Barriers.Witnesses (signed z.m.s) [(Base.ref A,true)] H
  M : ℝ
  hM : 4 ≤ M
  budget : ∀ b ∈ w, ∀ x, |signed z.m.s b x - x| ≤ M
  R : ℝ
  hR : 0 ≤ R
  total : R = w.length * M
  N : ℤ
  large : 100 * (H + R + 10) < (N : ℝ)
  r₀ : ℕ
  rules : ∀ b ∈ w, K2179.Baseline.RuleAt ternary (signed z.m.s b) (H + 2*R + 4) r₀
  P : Pair B.C N r₀
  disjoint : Disjoint P.U.T P.V.T
  u₀ : Line
  v₀ : Line
  oldU : restrict P.subU z.value = (fun _ => u₀)
  oldV : restrict P.subV z.value = (fun _ => v₀)
  G : Insertion z.m.s (Base.extra A) (common (Pattern.ports P.U z.a z.b)) grids (fun _ => u₀)
  y : State A B.C B.α
  hy : y ∈ B.states
  letters : y.m.s = G.lift
  inputs : G.inputs = Pattern.boxes P.U y.a
  root_mono : StrictMono G.root.fn
  above : State.Above G.cover (alter z P.subU (fun _ => assigned G.f ())
    (Local.Regular.const _)) y
  u : Line
  v : Line
  constU : restrict P.subU y.value = (fun _ => u)
  constV : restrict P.subV y.value = (fun _ => v)
  liftU : G.cover.maps (assigned G.f ()) u
  liftV : G.cover.maps v₀ v
  safe : Insertion.Safe P G w R H

namespace Entrance

lemma witnessed_larger {d : ℕ} {w : Word d} {s : Tuple d} {H R : ℝ}
    (h : K2179.Barriers.Witnesses (signed s) w H) (le : H ≤ R) :
    K2179.Barriers.Witnesses (signed s) w R := by
  intro a
  obtain ⟨x,y,hx,hy,hl,hr⟩ := h a
  have sub : Icc a (a + H) ⊆ Icc a (a + R) := Icc_subset_Icc_right (by linarith)
  exact ⟨x,y,fun i j e => sub (hx i j e),fun i j e => sub (hy i j e),hl,hr⟩

lemma lift_constant {s t : State A C α} (e : State.Above L s t)
    (sub : U.T ⊆ C.T) {v : Line} (hv : restrict sub s.value = (fun _ => v)) :
    ∃ u : Line, restrict sub t.value = (fun _ => u) ∧ L.maps v u := by
  have maps (i : U.T) : L.maps v (restrict sub t.value i) := by
    have h : L.maps (restrict sub s.value i) (restrict sub t.value i) :=
      e.profile ⟨i,sub i.property⟩
    rw [hv] at h
    exact h
  obtain ⟨p,hp⟩ := U.nonempty
  refine ⟨_,?_,maps ⟨p,hp⟩⟩
  funext j
  exact DFunLike.ext _ _ (congrFun (L.unique (maps j) (maps ⟨p,hp⟩)))

lemma separate {N : ℤ} {r : ℕ} (P : Pair C N r) (hk : 0 < (P.k : ℝ)) :
    Disjoint P.U.T P.V.T := by
  apply disjoint_left.mpr
  intro t hu hv
  rcases controller_gap P hk.le ⟨t,hu⟩ ⟨t,hv⟩ with e|e <;>
    change center t + P.k ≤ center t at e <;> linarith

variable (D : Entrance B z w)

theorem copied (t u : D.P.U.T) : range (D.G.piece w t) = range (D.G.piece w u) := by
  apply D.safe.piece_range _ D.rules
  linarith [scale D.P D.large,D.hH,D.hR]

theorem bound (t : D.P.U.T) (i : D.G.positive w t) (x : ℝ) :
    |D.G.piece w t i x| ≤ D.H + D.R + 4 := D.safe.piece_bound t i x

theorem carrier : Carries (Pattern.ports D.P.U D.y.a D.y.b) (D.G.lift (Base.extra A))
    (fun _ => D.u) := by
  rw [← D.letters,← D.constU]
  exact selected _ _

def correspondence : D.G.fibers.Corresponds (Base.extra A) D.G.sites
    (Pattern.ports D.P.U (fragment D.y.a D.G.root)
      (fragment D.y.b ((Recursion.Chart.whole D.u).comp D.G.root))) :=
  D.G.correspondence (carries_fragment D.carrier D.G.root)
    (by intro j x; rw [D.inputs]; rfl)

theorem exists_of_witnesses (B : Stage A) (z : State A B.C B.α) (hz : z ∈ B.states)
    (w : Word A.d) (hw : ∃ H : ℝ, 0 < H ∧ K2179.Barriers.Witnesses (signed z.m.s) w H) :
    Nonempty (Entrance B z w) := by
  have : Countable B.α := B.small
  obtain ⟨h₁,hpos,h₁w⟩ := hw
  have hne : eval z.m.s [(Base.ref A,true)] ≠ 1 := by
    rw [apply_eval]
    change z.m.s (Base.ref A) * 1 ≠ 1
    rw [mul_one]
    exact B.marked _ ⟨z,hz,rfl⟩
  obtain ⟨h₂,_,h₂w⟩ := Local.recurring z.m.rules _ hne
  let H := max h₁ h₂
  have hH : 0 < H := hpos.trans_le (le_max_left _ _)
  have witness := witnessed_larger h₁w (le_max_left h₁ h₂)
  have witnessRef := witnessed_larger h₂w (le_max_right h₁ h₂)
  obtain ⟨M,hM,hm⟩ := common_budget z.m.rules w
  let R := (w.length : ℝ) * M
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  obtain ⟨r,hr⟩ := K2179.Baseline.word_windows (signed_rule z.m.rules) w (H + 2*R + 4)
  obtain ⟨r',hr'⟩ := z.regular
  let r₀ := max r r'
  have rules : ∀ b ∈ w, K2179.Baseline.RuleAt ternary (signed z.m.s b) (H + 2*R + 4) r₀ :=
    fun b hb => (hr b hb).enlarge (le_max_left _ _)
  obtain ⟨N,hN⟩ := exists_int_gt (100 * (H + R + 10))
  have big : 4 ≤ N := by exact_mod_cast (show 4 ≤ (N : ℝ) by linarith)
  obtain ⟨P⟩ := paired B.C N big r₀
  have disj := separate P (by linarith [scale P hN])
  obtain ⟨u₀,v₀,oldU,oldV⟩ := Pair_const P z.value
    (fun t u h => hr' t u (word_shrink h (le_max_right r r')))
  let F := common (Pattern.ports P.U z.a z.b)
  have carry : Carries F (z.m.s (Base.extra A)) (fun _ => u₀) := by
    have hc := selected z P.subU
    rw [oldU] at hc
    exact carries_common hc
  obtain ⟨f,x,hfx⟩ := good_exists z.m.s (Base.extra A) F grids
  let z' := alter z P.subU (fun _ => assigned f ()) (Local.Regular.const _)
  have hz' : z' ∈ B.states := inside B hz P.subU _ (Local.Regular.const _)
  have mark : z'.m.s = Generic.marked z.m.s (Base.extra A) F (fun _ => u₀) f := by
    dsimp only [z']
    rw [alter_tuple,oldU]
    rfl
  obtain ⟨R₀,lifts⟩ := B.lifts z' hz'
  obtain ⟨L,hL,root,mono,down⟩ := Inflation.enlarge R₀ x
  obtain ⟨y,hy,above⟩ := lifts L hL
  have letters : L.Marks (Generic.marked z.m.s (Base.extra A) F (fun _ => u₀) f) y.m.s := by
    rw [← mark]
    exact above.marks
  have hi : ∀ j, L.maps (F.input j) (Pattern.boxes P.U y.a j) := by
    intro j
    have e := L.comp (pose_map L j.1) (above.input j.2)
    exact e
  let G : Insertion z.m.s (Base.extra A) F grids (fun _ => u₀) :=
    ⟨carry,f,x,hfx,L,y.m.s,letters,Pattern.boxes P.U y.a,hi,root,down⟩
  obtain ⟨u,hu,elu⟩ := lift_constant above P.subU
    (show restrict P.subU z'.value = (fun _ => assigned f ()) from put_selected P.subU z.value (fun _ => assigned f ()))
  obtain ⟨v,hv,elv⟩ := lift_constant above P.subV
    (show restrict P.subV z'.value = (fun _ => v₀) from
      (put_elsewhere P.subU P.subV disj z.value (fun _ => assigned f ())).trans oldV)
  obtain ⟨safe⟩ := Insertion.safe_exists P G hH.le hR hN witness (G.budget hM hm)
  exact ⟨⟨H,hH,witness,witnessRef,M,hM,hm,R,hR,rfl,N,hN,r₀,rules,P,disj,
    u₀,v₀,oldU,oldV,G,y,hy,rfl,rfl,mono,above,u,v,hu,hv,elu,elv,safe⟩⟩

#print axioms exists_of_witnesses

end Entrance
end K2180.Arena
