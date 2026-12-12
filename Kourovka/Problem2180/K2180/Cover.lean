import K2180.Assembly
import K2180.Ports
import K2180.RecursionLift
import K2179.Baseline

/-! Equivariant enlargements, local rules, and recurring movement. -/
namespace K2180
open History Recursion Set K2179.Recurrence K2179.Baseline
noncomputable section

/-- Only the arrows being used need to belong to the relation. -/
structure Cover extends Enlargement where
  unit : maps id id
  germ : ∀ {f g f' g' : ℝ → ℝ}, maps f f' → maps g g' →
    ∀ U : Set ℝ, IsOpen U → EqOn f g U → EqOn f' g' (π ⁻¹' U)
  shifts : ∀ n : ℤ, maps (fun x => x + (n : ℝ) / 2) (fun x => x + (n : ℝ) / 2)
  flips : ∀ n : ℤ, maps (fun x => (n : ℝ) / 2 - x) (fun x => (n : ℝ) / 2 - x)
  inverse : ∀ {f g : Line}, maps f g → maps f.symm g.symm

namespace Cover
variable (L : Cover)

theorem continuous : Continuous L.π := L.mono.continuous_of_surjective L.onto

theorem zero : L.π 0 = 0 := by
  have e := L.proj (L.flips 0) 0
  simp only [Int.cast_zero,zero_div,sub_zero,zero_sub] at e
  linarith

theorem half (n : ℤ) : L.π ((n : ℝ) / 2) = (n : ℝ) / 2 := by
  simpa only [zero_add,L.zero] using L.proj (L.shifts n) 0

theorem bounded (x : ℝ) : |L.π x - x| ≤ 1 := by
  let n := ⌊2*x⌋
  have hn : (n : ℝ) ≤ 2*x := Int.floor_le _
  have hn' : 2*x < (n : ℝ)+1 := Int.lt_floor_add_one _
  have h := L.mono (show (n : ℝ)/2 ≤ x by linarith)
  have k := L.mono (show x ≤ ((↑(n+1 : ℤ)) : ℝ)/2 by push_cast; linarith)
  rw [L.half] at h k
  push_cast at k
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {L} {f f' : Line}

theorem rules (a : L.maps f f') (r : Rule ternary f) : Rule ternary f' := by
  obtain ⟨D,hD,hd⟩ := r.bounded
  refine ⟨⟨D + 2,by linarith,?_⟩,?_⟩
  · intro x
    have h := hd (L.π x)
    rw [← L.proj a] at h
    obtain ⟨a₁,a₂⟩ := abs_le.mp h
    obtain ⟨b₁,b₂⟩ := abs_le.mp (L.bounded x)
    obtain ⟨c₁,c₂⟩ := abs_le.mp (L.bounded (f' x))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro M
  obtain ⟨n,hn⟩ := r.windows (M+2)
  refine ⟨n,?_⟩
  intro i j x hx
  let U := Ioo ((i:ℝ)/2-(M+2)) ((i:ℝ)/2+(M+2))
  have hu (y : ℝ) (hy : y ∈ U) : |y - (i:ℝ)/2| ≤ M+2 := by
    change _ < y ∧ y < _ at hy
    exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h : L.π x ∈ U := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    obtain ⟨k₁,k₂⟩ := abs_le.mp (L.bounded x)
    exact ⟨by linarith,by linarith⟩
  constructor
  · intro e
    have k := L.germ (L.comp a (L.shifts (j-i))) (L.comp (L.shifts (j-i)) a)
      U isOpen_Ioo (fun y hy => by
        simpa only [Function.comp_apply,Int.cast_sub] using (hn i j y (hu y hy)).1 e) (show x ∈ L.π ⁻¹' U from h)
    simpa only [Function.comp_apply,Int.cast_sub] using k
  · intro e
    have k := L.germ (L.comp a (L.flips (j+i))) (L.comp (L.flips (j+i)) a)
      U isOpen_Ioo (fun y hy => by
        simpa only [Function.comp_apply,Int.cast_add] using (hn i j y (hu y hy)).2 e) (show x ∈ L.π ⁻¹' U from h)
    simpa only [Function.comp_apply,Int.cast_add] using k

variable {d : ℕ} {s t : Tuple d}
def Marks (L : Cover) (s t : Tuple d) : Prop := ∀ i, L.maps (s i) (t i)

theorem Marks.signed_map (m : L.Marks s t) (i : Fin d × Bool) :
    L.maps (signed s i) (signed t i) := by
  rcases i with ⟨j,_|_⟩
  · exact L.inverse (f := s j) (g := t j) (m j)
  exact m j

theorem Marks.eval_map (m : L.Marks s t) (w : Word d) : L.maps (⇑(eval s w : Line)) (⇑(eval t w : Line)) := by
  rw [apply_eval,apply_eval]
  induction w with
  | nil => exact L.unit
  | cons i w ih => have e := L.comp (m.signed_map i) ih; exact e

def Marks.lift (m : L.Marks s t) : Lift s t where
  π := L.π
  mono := L.mono
  onto := L.onto
  letters i := L.proj (m i)
  germs w v := L.germ (m.eval_map w) (m.eval_map v)

theorem Marks.carries {α T : Type} {B B' : Ports.Copies α T} {p p' : T → Line}
    (m : L.Marks s t) (i : Fin d)
    (hi : ∀ a, L.maps (B.input a) (B'.input a))
    (ho : ∀ a, L.maps (B.output a) (B'.output a))
    (he : ∀ a, B'.place a = B.place a) (hp : ∀ j, L.maps (p j) (p' j))
    (h : Ports.Carries B (s i) p) : Ports.Carries B' (t i) p' := by
  intro a x
  rw [he]
  exact Enlargement.agree (L.comp (m i) (hi a)) (L.comp (ho a) (hp (B.place a))) (h a) x

end Cover

namespace Local
abbrev Law := K2179.Baseline.Rule ternary
variable {d : ℕ} {s : Tuple d}

theorem initial (A : Base.Alphabet) (i : Fin A.d) : Law (Base.tuple A 1 i) := by
  obtain ⟨k,rfl⟩ := A.index.surjective i
  cases k with
  | none => rw [show A.index none = Base.extra A by rfl,Base.aux]; exact Rule.one _
  | some j => rw [Base.static]; exact generator_rule A.generators j

theorem signed_rule (h : ∀ i, Law (s i)) (i : Fin d × Bool) : Law (signed s i) := by
  unfold signed
  split
  · exact h _
  · exact (h _).inv

theorem eval_rule (h : ∀ i, Law (s i)) (w : Word d) : Law (eval s w) := by
  rw [apply_eval]
  exact Rule.eval (signed_rule h) w

theorem recurring (h : ∀ i, Law (s i)) (w : Word d) (hm : eval s w ≠ 1) :
    ∃ H : ℝ, 0 < H ∧ K2179.Barriers.Witnesses (signed s) w H := by
  obtain ⟨x,hx⟩ : ∃ x, eval s w x ≠ x := by
    by_contra! e
    exact hm (DFunLike.ext _ _ e)
  rw [apply_eval] at hx
  exact witnesses ternary_quasiPeriodic (signed_rule h) (w := w) (x := x) hx

end Local
#print axioms Cover.rules
#print axioms Local.recurring
end
end K2180
