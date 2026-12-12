import K2180.GenericSetup
import K2180.RecursionControlLift

/-! A complete terminal assignment or a later free assignment is precisely
a change of the open level-one input family in the marked letter. -/

noncomputable section
namespace K2180.Recursion.Child
open Set Local Arena Ports History
open Generic.Fibers (replace)

variable {A : Base.Alphabet} {U C : Sites} {α κ δ : Type} {z y : State A C α}
  {s : U.T ⊆ C.T} {w u v k : Word A.d}

namespace Normal
variable (B : Normal z s δ)

def occurrences := Pattern.ports U (Generic.fragment z.a B.D) (Generic.fragment z.b B.F)

lemma occurrence_carries : Carries B.occurrences (z.m.s (Base.extra A)) B.q := by
  rintro ⟨t,i⟩ x
  refine (selected z s (t,i) (B.D x)).trans ?_
  exact congrArg (Pattern.boxes U z.b (t,i)) (B.acts t x)

theorem tuple_of_program (p q : U.T → Line) (hr : Local.Regular (C := U) p)
    (he : ∀ t, p t = B.F.put (q t * (B.q t)⁻¹) * restrict s z.value t) :
    (alter z s p hr).m.s = replace z.m.s (Base.extra A) B.occurrences B.q q := by
  rw [alter_tuple,replace]
  apply congrArg (Function.update z.m.s (Base.extra A))
  ext x
  by_cases hx : Hit (Pattern.boxes U z.a) x
  · obtain ⟨⟨t,i⟩,b,rfl⟩ := hx
    refine ((selected z s).changed p (t,i) b).trans ?_
    change Pattern.boxes U z.b (t,i) (p t b) = _
    rw [he]
    change Pattern.boxes U z.b (t,i) (B.F.put (q t * (B.q t)⁻¹) (restrict s z.value t b)) = _
    by_cases ha : b ∈ range B.D
    · obtain ⟨r,rfl⟩ := ha
      rw [B.acts,Chart.put_on]
      change Pattern.boxes U z.b (t,i) (B.F (q t ((B.q t).symm (B.q t r)))) = _
      rw [OrderIso.symm_apply_apply]
      exact ((B.occurrence_carries.changed q) (t,i) r).symm
    have hn : restrict s z.value t b ∉ range B.F := by
      rintro ⟨r,er⟩
      apply ha
      refine ⟨(B.q t).symm r,(restrict s z.value t).injective ?_⟩
      rw [B.acts,OrderIso.apply_symm_apply,er]
    have hoff : ¬ Hit B.occurrences.input (Pattern.boxes U z.a (t,i) b) := by
      rintro ⟨j,r,e⟩
      change Pattern.boxes U z.a j (B.D r) = _ at e
      have h := z.a.apart U e
      subst j
      exact ha ⟨r,(Pattern.boxes U z.a _).inj e⟩
    rw [Chart.put_off _ _ hn,B.occurrence_carries.off q hoff]
    exact (selected z s (t,i) b).symm
  rw [(selected z s).off p hx]
  symm
  apply B.occurrence_carries.off
  rintro ⟨j,r,he'⟩
  exact hx ⟨j,B.D r,he'⟩

theorem free_tuple (r : U.T → Line) (hr : Local.Regular (C := U) r) :
    (B.binding.next r hr).m.s = replace z.m.s (Base.extra A) B.occurrences B.q (B.newQ r) :=
  B.tuple_of_program (B.binding.program r) _ (B.binding.program_regular hr) (B.program_eq r)

theorem Above.occ_input {L : Cover} {B : Normal z s δ} {B' : Normal y s δ}
    (h : B.Above B' L) (j : U.T × α) : L.maps (B.occurrences.input j) (B'.occurrences.input j) := by
  have e := L.comp (L.comp (pose_map L j.1) (h.old.input j.2)) h.entry
  exact e

theorem Above.occ_output {L : Cover} {B : Normal z s δ} {B' : Normal y s δ}
    (h : B.Above B' L) (j : U.T × α) : L.maps (B.occurrences.output j) (B'.occurrences.output j) := by
  have e := L.comp (L.comp (pose_map L j.1) (h.old.output j.2)) h.exit
  exact e

end Normal

namespace Control
variable (D : Control z s κ w u v k)

theorem terminal_tuple (p : U.T → Term → Line) (hp : Local.Regular (C := U) p) :
    (D.next p hp).m.s = replace z.m.s (Base.extra A) D.B.occurrences D.B.q
      (fun i => (D.terminal p i).q) := by
  apply D.B.tuple_of_program (D.program p) _ (D.program_regular hp)
  intro i
  rw [D.track.param]
  exact D.program_eq p i

end Control
end K2180.Recursion.Child
