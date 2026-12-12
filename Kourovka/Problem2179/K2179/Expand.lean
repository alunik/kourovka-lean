import K2179.Letters
import K2179.Postcompose

/-! A finite word determines an ordered list of signed layers, their fixed
coordinate changes, and one total template. The description works before
the common prefix and the inserted pair have been specified. -/
namespace K2179.Letters
open K2179.Sep K2179.Layers K2179.Bridge K2179.NormalForm
noncomputable section

def Template.inverse (A : Template) : Template :=
  ⟨A.T.symm, A.finite.inverse A.T.symm_apply_apply A.T.apply_symm_apply A.T.symm.continuous,
    A.dense.inverse A.T.symm_apply_apply A.T.apply_symm_apply A.T.continuous,
    Postcompose.symm_inc A.T A.inc⟩

structure Atom where
  L : Letter
  b : Bool
  B : Template

def Atom.P (e : Atom) := e.B.T.symm
def Atom.U (e : Atom) := e.L.U e.b
def Atom.sign (e : Atom) := sgn e.b

def Atom.actual (p : Word) {q : Insert.Pair} (hq : Insert.Valid q) (e : Atom) :=
  e.P.toEquiv * e.L.part e.b p hq * e.P.toEquiv⁻¹

def run (w : List Letter) {q : Insert.Pair} (hq : Insert.Valid q) :=
  (w.map fun l => l.atPair hq).prod

theorem expand (w : List Letter) :
    ∃ (T : Template) (l : List Atom), ∀ p {q : Insert.Pair} (hq : Insert.Valid q),
      run w (into_valid p hq) = T.T.toEquiv * (l.map (Atom.actual p hq)).prod := by
  induction w with
  | nil =>
    refine ⟨Template.unit, [], fun _ _ _ => ?_⟩
    rw [List.map_nil, List.prod_nil, mul_one]
    rfl
  | cons a w ih =>
    obtain ⟨B, l, ih⟩ := ih
    refine ⟨a.base.times B, ⟨a,false,B⟩ :: ⟨a,true,B⟩ :: l, ?_⟩
    intro p q hq
    change a.atPair (into_valid p hq) * run w (into_valid p hq) = _
    rw [a.split p hq, ih p hq, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    change _ = (a.base.T.toEquiv * B.T.toEquiv) *
      ((B.T.toEquiv⁻¹ * a.part false p hq * B.T.toEquiv) *
      ((B.T.toEquiv⁻¹ * a.part true p hq * B.T.toEquiv) * _))
    group

theorem ready {ι τ : Type} [Finite ι] [Finite τ] (a : ι → Atom)
    (ts : τ → Template) (u : Word) :
    ∃ p, Aligned (fun i => (a i).P) (fun i => (a i).U) (u ++ p) ∧
      ∀ t, ∀ v ∈ combined (fun i => (a i).P) (fun i => (a i).U) (u ++ p),
        Patch (ts t).T v := by
  let S := fun z : τ × ι => (ts z.1).times (a z.2).B.inverse
  obtain ⟨p,hs⟩ := refine_all Set.univ (Set.finite_univ : (Set.univ : Set (τ × ι)).Finite)
    (fun z => Straight (S z).T) (fun z => Straight.extend (S z).T)
    (fun z _ => (S z).finite.straight (S z).dense) u
  obtain ⟨q,hq⟩ := prepare (P := fun i => (a i).P) (U := fun i => (a i).U)
    (fun i => (a i).B.inverse.finite) (fun i => (a i).B.inverse.dense)
    (fun i => (a i).L.free _) (fun i => (a i).L.reg _) (u ++ p)
  refine ⟨p ++ q, ?_⟩
  rw [← List.append_assoc]
  refine ⟨hq, ?_⟩
  rintro t v ⟨i,_,⟨w,_,rfl⟩,hv⟩
  obtain ⟨v',e⟩ := Straight.extend _ _ q (hs (t,i) (Set.mem_univ _)) w
  exact ⟨v', fun x => by rw [← hv]; exact e x⟩

def decode {ι : Type} (a : ι → Atom) {q : Insert.Pair}
    (hq : Insert.Valid q) (p : Word) (i : ι) :=
  (a i).L.part (a i).b p hq

/-- Reattach the template after summing the aligned exponents. -/
theorem reassemble {ι : Type} [Finite ι] (a : ι → Atom) (p : Word)
    (ha : Aligned (fun i => (a i).P) (fun i => (a i).U) p)
    (T : Template)
    (hp : ∀ v ∈ combined (fun i => (a i).P) (fun i => (a i).U) p, Patch T.T v)
    (l : List ι) (M : ℕ) (hM : l.length ≤ M) :
    ∃ R : Letter, ∀ {f : Insert.Pair} (hf : Insert.Valid f),
      T.T.toEquiv * ((l.map a).map (Atom.actual p (Wandering.move_valid M hf))).prod =
        R.atPair hf := by
  let P := fun i => (a i).P
  let U := fun i => (a i).U
  let D := combined P U p
  have fp : ∀ i, FiniteState (P i) := fun i => (a i).B.inverse.finite
  have ru : ∀ i, Reg (U i) := fun i => (a i).L.reg _
  obtain ⟨m, hm, hr, he⟩ := aligned_product ha fp ru (fun i => (a i).sign)
    (fun i => abs_sgn _) l
  have hk := single_call ha.2 (regular_combined fp ru _) (fun w => (hm w).trans hM) hr
  have ht := Postcompose.admissible_store (d := subcharts D) (G := fun v : ↥D => step M (m v.val)) (disjoint ha.2)
    hk T.T T.inc T.finite T.dense (fun w => hp w w.property)
  refine ⟨⟨_,ht⟩, ?_⟩
  intro f hf
  let hv := Wandering.move_valid M hf
  have h := he (Insert.perm hv) (decode a hv p)
    (fun i => layer_acts ((a i).L.free _) p _ hv)
  rw [List.map_map]
  apply Equiv.ext
  intro x
  change T.T ((l.map (Atom.actual p hv ∘ a)).prod x) = T.T (combine D m M f false x)
  apply congrArg T.T
  by_cases hit : ∃ w ∈ D, ∃ y, x = front w y
  · obtain ⟨w,hw,y,rfl⟩ := hit
    exact (h.1 w hw y).trans (by
      rw [front_eq, front_eq, ← step_eval _ _ hf]
      exact (Insert.pack_in (disjoint ha.2) (fun u => step M (m u) f)
        false ⟨w,hw⟩ y).symm)
  · have ho : ¬ Insert.Hit (subcharts D) x := by
      rintro ⟨u,y,hy⟩
      exact hit ⟨u.val,u.property,y,hy.trans (front_eq _ _).symm⟩
    exact (h.2 x hit).trans (Insert.pack_out ho (fun u => step M (m u) f) false).symm

#print axioms expand
#print axioms reassemble
end
end K2179.Letters
