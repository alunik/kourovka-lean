import Caprace.MarkedContext
import Caprace.Clipped

/-!
# A return on an interval avoiding all the marks made in that interval

For each fixed reference forest, a single successful pair of actual
forest and marked digits suffices to obtain the sparse comparison.
The resulting bound controls the entire set of returning input rays.
-/

noncomputable section
open scoped Classical

namespace Caprace.Spine.Context
open Probe

variable {n R H N L : ℕ} {σ : ℕ → Bool}

/-- Joint return and good-history bound in the absence of both current
and earlier marked addresses within the interval. -/
theorem raw_return (C : Context n R H σ)
    (hd : 401 ≤ n+1) (hn : 1 ≤ N) (hL : N ≤ L) (hk : C.limit ≤ N)
    (hN : H+C.limit ≤ N+1) (hR : H+C.limit ≤ R)
    (hgood : ∀ D ∈ C.good, Probe.Regular D L) : C.RawReturn N := by
  intro U hu hlen l k hlk P hp
  have hr : Red U := by
    have h : Red (C.z :: (U ++ [bar C.z])) := hu
    have hh : Red (U ++ [bar C.z]) := by simpa [Red] using List.IsChain.drop h 1
    exact (List.isChain_append.mp hh).1
  have hmax : H+(l+k) ≤ R := by omega
  let A : Forest n R → Prop := fun W =>
    P W ∧ C.model.event .ret U (l+k) W ∧ C.avoids U l k W ∧ C.silent U l k W
  let _ : Nonempty (Ray (fun i => width n σ (l+i)) k) :=
    ⟨fun i => ⟨0, by simp only [width, size]; split <;> omega⟩⟩
  refine (C.plan hmax).probability A P (fun W E hW he => hp W E hW.1 he) ?_
  intro E _
  let B : Ray (fun i => width n σ (l+i)) k → Prop :=
    fun x => ∃ W, (C.plan hmax).Linked W E x ∧ A W
  change uProb B ≤ _
  by_cases h : ∃ x, B x
  · obtain ⟨x,W,hw,_,⟨⟨_,D,hdg,hmatch⟩,_⟩,_,_⟩ := h
    have hsp := C.real_sparse hw.sparse
    have hbound := clipped_return hd (hgood D hdg) hsp hmatch hn hL
      (hlk.trans hk) (by omega) hmax U hr (ret_ne_nil hu) hlen (C.model.out l E)
    refine le_trans (uProb_mono ?_) hbound
    rintro y ⟨V,hv,_,hev,ha,hs⟩
    have hret : readPerm (C.model.law (l+k) V) U (C.model.out (l+k) V) =
        C.model.out (l+k) V := hev.2
    rw [C.clean_read hv ha hs, C.linked_out hv] at hret
    exact hret
  · have hempty : B = fun _ => False := funext fun x => propext
      ⟨fun hx => h ⟨x,hx⟩, False.elim⟩
    rw [hempty]
    simp only [uProb, ↓reduceIte, Finset.sum_const_zero, zero_div]
    exact mul_nonneg (Rates.F_nonneg hd N) (pow_nonneg (Rates.ρ_pos hd).le k)

end Caprace.Spine.Context

