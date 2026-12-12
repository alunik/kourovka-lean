import K937.Coordinate
import K937.Transfer
import K937.Diagonal
import K937.Topology

open Filter Topology

namespace K937.Tower
open Ultra
noncomputable section
variable {P : Type} [Group P] [TopologicalSpace P] {c : Chain P} (T : Tower c)

def onStage (n : ℕ) : P →* ((T.D n).K ≃+* (T.D n).K) :=
  (T.A n).ρ.comp (c.proj n)

theorem stage_iso (n : ℕ) (p : P) (x : (T.D n).K) :
    (T.D n).v (T.onStage n p x) = (T.D n).v x := (T.A n).iso _ _

def action : P →* ((limit T.D).K ≃+* (limit T.D).K) :=
  coord T.D T.onStage T.stage_iso

/-- For an element detected at level i, the detection precision remains
uniform at all higher levels. The witnesses need not themselves be compatible. -/
theorem faithful : Function.Injective T.action := by
  apply (injective_iff_map_eq_one _).mpr
  intro p hp
  apply c.sep p
  intro i
  by_contra hi
  have witness (n : ℕ) : ∃ x : (T.D n).K, (T.D n).Ge x 0 ∧
      (i ≤ n → ¬ (T.D n).Ge (T.onStage n p x - x) (T.r i)) := by
    by_cases h : i ≤ n
    · obtain ⟨x,hx,he⟩ := T.moved i n h p hi
      exact ⟨x,hx,fun _ => he⟩
    · exact ⟨0,(T.D n).ge_zero _,fun hn => (h hn).elim⟩
  choose x hx hw using witness
  let a : bd T.D := ⟨x,0,Eventually.of_forall hx⟩
  let w : (limit T.D).K := Ultra.mk T.D a
  have hh : (limit T.D).Ge (T.action p w - w) (T.r i) := by
    rw [hp, RingAut.one_apply, sub_self]
    exact (limit T.D).ge_zero _
  obtain ⟨n,hn,hk⟩ := ((large (i:=i)).and
    ((coord_diff T.D T.onStage T.stage_iso p a (T.r i)).mp hh)).exists
  exact hw n hn hk

theorem cont [IsTopologicalGroup P] :
    letI := (limit T.D).nf
    Continuous (fun z : P × (limit T.D).K => T.action z.1 z.2) := by
  apply (limit T.D).continuous_action T.action (coord_iso T.D T.onStage T.stage_iso)
  intro i
  refine ⟨(c.proj i).ker, (c.op i).mem_nhds ((c.proj i).ker.one_mem), ?_⟩
  intro p hp x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I:=small T.D) x
  apply (coord_diff T.D T.onStage T.stage_iso p a i).mpr
  filter_upwards [large (i:=i), (limit_ge T.D a _).mp hx] with n hn he
  exact T.fixed i n hn p hp _ he

end
end K937.Tower
