import K2180.TransportLayers
import K2180.TransportMarkers
import K2180.Windows

/-! Geometry for marked pairs. The partition is taken on the controller
sites, while each output box covers the two adjacent marker intervals. -/
namespace K2180.Transport
open Set Local
open K2179.Localized (Site chart shift Separated)
open K2179.Charts (dyad)
noncomputable section

abbrev Nearby (t : ℤ → ℝ) (i : ℤ) : Set ℝ := Icc (t (i-1)) (t (i+1))

def Assignment.Neighbors {τ : Type} {T : τ → Set Site} (Q : Assignment T)
    (π : ℝ → ℝ) (B : τ → Box) (t : ℤ → ℝ) : Prop :=
  ∀ j (p : T j), Nearby t (Q.number j p) ⊆ cell π p (B j)

namespace Markers

variable {C : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair C D r}
variable (M : Markers P) (F : Windows.Partition P.V (4*M.working))

def number (j : F.ι) : (F.cells j).T ↪ ℤ where
  toFun p := M.v.symm ⟨p,F.sub j p.property⟩
  inj' := by
    intro p q h
    exact Subtype.ext (congrArg (fun z : P.V.T => z.val) (M.v.symm.injective h))

theorem numbered (j : F.ι) (p : (F.cells j).T) :
    M.v (M.number F j p) = ⟨p,F.sub j p.property⟩ :=
  M.v.apply_symm_apply _

def assignment : Assignment (fun j => (F.cells j).T) := by
  classical
  have := F.finite
  letI := Fintype.ofFinite F.ι
  refine ⟨M.number F,?_,?_,Finset.univ.toList,Finset.nodup_toList _,by simp⟩
  · intro i j ne p q h
    apply ne
    have e := congrArg M.v h
    rw [M.numbered,M.numbered] at e
    exact (F.unique ⟨p,F.sub i p.property⟩ i p.property).symm.trans
      ((congrArg F.tag e).trans (F.unique ⟨q,F.sub j q.property⟩ j q.property))
  intro n
  refine ⟨F.tag (M.v n),⟨M.v n,F.belongs (M.v n)⟩,?_⟩
  exact M.v.symm_apply_apply n

theorem win (A : Base.Alphabet) (j : F.ι) :
    Window (FreeGroup.lift A.B) (F.cells j).T (-(M.working : ℝ)) M.working := by
  apply Window.ternary A (F.cells j).rule
  apply Windows.wide_separated (F.spaced j)
  have e : 0 < (M.working : ℝ) := by exact_mod_cast M.work_pos
  push_cast
  linarith

end Markers

theorem fixes_integer {π : ℝ → ℝ} (h : ∀ p x, π (chart p x) = chart p (π x)) (n : ℤ) :
    π n = n := by
  have h₀ := h (0,false) 0
  simp only [chart,Bool.false_eq_true,ite_false,neg_zero,Int.cast_zero,zero_add] at h₀
  have z : π 0 = 0 := by linarith
  simpa [chart,z] using h (n,true) 0

namespace Markers

variable {C : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair C D r}
variable (M : Markers P) (F : Windows.Partition P.V (4*M.working))

def margin : ℤ := 10 * (P.k + M.bound + 10)

theorem margin_pos : 0 < M.margin := by
  unfold margin
  have := M.positive
  have := M.bound_pos
  omega

def box : Box where
  lo := -(M.margin : ℝ)
  hi := M.margin
  left := dyad.neg_mem (intCast_mem dyad _)
  right := intCast_mem dyad _
  proper := neg_lt_self (by exact_mod_cast M.margin_pos)

theorem fits : M.box.In (-(M.working : ℝ)) M.working := by
  have h : (M.margin : ℝ) < M.working := by
    exact_mod_cast (show M.margin < M.working by
      have := M.margin_pos
      unfold margin working at *
      omega)
  exact ⟨neg_lt_neg h,h⟩

theorem v_bounds (i : ℤ) :
    M.pos i - 2*P.k ≤ (M.v i).val.1 ∧ (M.v i).val.1 ≤ M.pos i + 2*P.k := by
  have hk := M.positive
  have l := shift_bound (M.u i) (-P.k)
  have r := shift_bound (M.u i) P.k
  unfold pos
  rw [M.at_u,M.at_v]
  omega

theorem reaches (i : ℤ) :
    (M.v i).val.1 - M.margin < M.pos (i-1) ∧ M.pos (i+1) < (M.v i).val.1 + M.margin := by
  have h₁ := M.gap (i-1)
  rw [sub_add_cancel] at h₁
  have h₂ := M.gap i
  have e := M.v_bounds i
  have := M.positive
  have := M.bound_pos
  unfold margin
  omega

end Markers


namespace Markers

variable {C : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair C D r}
variable (M : Markers P) (F : Windows.Partition P.V (4*M.working))

theorem nearby_in {π : ℝ → ℝ} (mono : Monotone π)
    (fix : ∀ p x, π (chart p x) = chart p (π x)) (i : ℤ) :
    Nearby M.t i ⊆ atSite π (M.v i) M.box := by
  intro x hx
  have l : ((M.v i).val.1 : ℝ) - M.margin < M.t (i-1) := by
    unfold t
    exact_mod_cast (M.reaches i).1
  have r : M.t (i+1) < ((M.v i).val.1 : ℝ) + M.margin := by
    unfold t
    exact_mod_cast (M.reaches i).2
  have lo := mono hx.1
  have hi := mono hx.2
  have e (k : ℤ) : π (M.t k) = M.t k := fixes_integer fix _
  rw [e] at lo hi
  refine ⟨Windows.coord (M.v i) (π x),?_,Windows.in_out _ _⟩
  change -(M.margin : ℝ) < _ ∧ _ < (M.margin : ℝ)
  unfold Windows.coord
  split_ifs <;> constructor <;> linarith

theorem neighbors {π : ℝ → ℝ} (mono : Monotone π)
    (fix : ∀ p x, π (chart p x) = chart p (π x)) :
    (M.assignment F).Neighbors π (fun _ => M.box) M.t := by
  intro j p x hx
  have e := M.nearby_in mono fix (M.number F j p) hx
  rw [M.numbered] at e
  obtain ⟨y,hy,h⟩ := e
  exact ⟨y,⟨hy.1.le,hy.2.le⟩,h⟩

theorem on_model {A : Base.Alphabet} (m : Arena.Model A) :
    (M.assignment F).Neighbors m.π (fun _ => M.box) M.t :=
  M.neighbors F m.above_base.2.1 m.grid

end Markers

#print axioms Markers.win
#print axioms Markers.on_model

end
end K2180.Transport
