import Kourovka1324.PeelTermination
import Kourovka1324.PeelStage

open Filter Topology Set
noncomputable section
namespace K1324
universe u

namespace Peel
variable {G : Type u} [TopologicalSpace G]

/-- Even stages schedule a whole layer of the cover. Odd stages schedule the
current residual of one of the countably many elements of the base subgroup. -/
def schedule (D : ℕ → Set G) (b : ℕ → G) (n : ℕ) (r : G → G) :=
  if n % 2 = 0 then D (n/2) else {r (b (n/2))}

theorem schedule_expanded {D : ℕ → Set G} (hd : ∀ i, Expanded (D i))
    (b : ℕ → G) (n : ℕ) (r : G → G) : Expanded (schedule D b n r) := by
  unfold schedule
  split
  · exact hd _
  · refine ⟨fun _ => univ, fun x _ => ⟨isOpen_univ, mem_univ x⟩, ?_⟩
    intro z
    refine ⟨univ,univ_mem,?_⟩
    rintro x rfl y rfl _ _
    rfl

structure State (G : Type u) [Group G] [TopologicalSpace G] where
  U : Set G
  hu : U ∈ 𝓝 1
  r : G → G

variable {I : Type u} [Group G] [LinearOrder I] [OrderBot I] {B : Subgroup G}

def Stage.advance {R : Ranks G I B} {F : G → ℕ} {n : ℕ} {S : Set G}
    (s : State G) (p : Stage R F n s.U S) : State G where
  U := s.U ∩ {x | p.d x = 1}
  hu := by
    apply inter_mem s.hu
    change ∀ᶠ y in 𝓝 (1 : G), p.d y = 1
    simpa only [one_mul,p.one] using p.near 1
  r := fun x => (p.d (s.r x))⁻¹ * s.r x

end Peel
open Peel

/-- A well-founded rank with countable base, long tails and a countable
cover by expandable layers gives a locally concatenating binary code. -/
theorem makeCode {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LinearOrder I] [OrderBot I] [WellFoundedLT I] {B : Subgroup G}
    (R : Ranks G I B) (hB : (B : Set G).Countable) (hc : Central G)
    (gr : Growth R) (cov : Covered (Set.univ : Set G)) : HasCode G := by
  obtain ⟨F,hF⟩ := gr
  have long (t : G) (n : ℕ) : ∀ᶠ v in 𝓝 (1 : G), Long R F n t v := by
    filter_upwards [hF (R.r t) n] with v hv
    exact fun h => (hv h).2
  obtain ⟨D,hd,cover⟩ := id cov
  obtain ⟨e,he⟩ := Set.Countable.exists_surjective (show (B : Set G).Nonempty from
    ⟨1,B.one_mem⟩) hB
  let b : ℕ → G := fun j => e j
  let pick (n : ℕ) (s : State G) :=
    Classical.choice (makeStage R F cov hc long n s.U (schedule D b n s.r) s.hu
      (schedule_expanded hd b n s.r))
  let s : ℕ → State G := Nat.rec (motive := fun _ => State G) ⟨univ,univ_mem,id⟩
    (fun n st => (pick n st).advance st)
  let p (n : ℕ) := pick n (s n)
  let T : Trace G := {
    r := fun n => (s n).r
    d := fun n => (p n).d
    start := fun _ => rfl
    step := fun _ _ => rfl
    one := fun n => (p n).one
    inv := fun n => (p n).inv
    comm := fun n => (p n).comm
    near := fun n => (p n).near }
  have dec : Antitone fun n => (s n).U :=
    antitone_nat_of_succ_le (fun _ _ hx => hx.1)
  have gate (n : ℕ) (x : G) : T.r n x ∈ (s n).U := by
    induction n with
    | zero => exact mem_univ _
    | succ n ih => exact (p n).reset _ ih
  apply T.hasCode
  refine T.terminate R F ?_ ?_ ?_ (fun n => (p n).grow)
  · intro n x j hj
    have h : T.r n x ∈ (s (j+1)).U := dec hj (gate n x)
    exact h.2
  · intro x
    obtain ⟨j,hj⟩ := cover x (mem_univ x)
    refine ⟨2*j,(p (2*j)).hit x ?_⟩
    rw [schedule,ite_eq_left (by omega),show 2*j/2 = j by omega]
    exact hj
  · intro x hx
    obtain ⟨j,hj⟩ := he ⟨x,hx⟩
    have hb : b j = x := congrArg Subtype.val hj
    let n := 2*j+1
    have hit : T.d n (T.r n x) = T.r n x := by
      apply (p n).hit
      rw [schedule,ite_eq_right (show ¬ n % 2 = 0 by unfold n; omega),
        show n / 2 = j by unfold n; omega,hb]
      rfl
    exact ⟨n+1,by rw [T.step,hit,inv_mul_cancel]⟩

end K1324
