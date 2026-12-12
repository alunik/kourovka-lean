import Mathlib
import Kourovka1490.Spectral
import Kourovka1490.SpectralFilter
import Kourovka1490.SpectralOps

/-!
# The two-derivations contradiction

Two products of commuting linear forms extract the inner and outer frequencies
from the first Jacobi summand. A tuple outside both cyclic spectra would give
a further product annihilating this summand while acting by a nonzero scalar
on the extracted mode.
-/

namespace Kourovka1490.Spectral
noncomputable section
open scoped Classical

def Jacobi (c : Array2) (D : ℕ) : Prop :=
  ∀ i j k, c i j * c (i+j+D) k + c j k * c (j+k+D) i + c k i * c (k+i+D) j = 0

theorem Jacobi.tail {c : Array2} {D : ℕ} (hj : Jacobi c D) (t : ℕ) :
    Jacobi (tail t c) (D+t) := by
  intro i j k
  simp only [Spectral.tail]
  rw [show i+j+(D+t)+t = i+t+(j+t)+D by omega,
      show j+k+(D+t)+t = j+t+(k+t)+D by omega,
      show k+i+(D+t)+t = k+t+(i+t)+D by omega]
  exact hj (i+t) (j+t) (k+t)

def term (c d : Array2) (D : ℕ) : Triple := fun i j k => c i j * d (i+j+D) k

theorem Jacobi.cyclic {c : Array2} {D : ℕ} (hj : Jacobi c D) :
    term c c D + (rot (term c c D) + rot (rot (term c c D))) = 0 := by
  funext i j k
  simpa only [Pi.add_apply, Pi.zero_apply, term, rot, add_assoc] using hj i j k

/-- The two coordinate shifts in the inner pair advance the same outer index. -/
def inner (a : ℂ) : Form := ⟨0, 1-a, -a, 0⟩

def outer (a : ℂ) : Form := ⟨1-a, 0, 0, -1⟩

theorem act_inner {c : Array2} (h : Step c) (d : Array2) (a : ℂ) (D : ℕ) :
    act (inner a) (term c d D) = term (diff a c) d (D+1) := by
  funext i j k
  simp only [act, inner, term, diff]
  rw [show i+1+j+D = i+j+(D+1) by omega, show i+(j+1)+D = i+j+(D+1) by omega]
  linear_combination a * d (i+j+(D+1)) k * h i j

theorem act_outer {d : Array2} (h : Step d) (c : Array2) (a : ℂ) (D : ℕ) :
    act (outer a) (term c d D) = term c (diff a d) D := by
  funext i j k
  simp only [act, outer, term, diff]
  linear_combination c i j * h (i+j+D) k

theorem ops_inner {c : Array2} (h : Step c) (d : Array2) (l : List ℂ) (D : ℕ) :
    ops (l.map inner) (term c d D) = term (filt l c) d (D+l.length) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ops, ih, act_inner (h.filt l), filt, List.length_cons]
    rfl

theorem ops_outer {d : Array2} (h : Step d) (c : Array2) (l : List ℂ) (D : ℕ) :
    ops (l.map outer) (term c d D) = term c (filt l d) D := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ops, ih, act_outer (h.filt l), filt]

theorem pure_term {a g : ℂ} {c d : Array2} (hc : Mode a c) (hd : Mode g d) (D : ℕ) :
    Pure (a*g) ((1-a)*g) (1-g) (term c d D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k
    simp only [term, hc.1]
    rw [show i+1+j+D = i+j+D+1 by omega, hd.1]
    ring
  · intro i j k
    simp only [term, hc.2]
    rw [show i+(j+1)+D = i+j+D+1 by omega, hd.1]
    ring
  · intro i j k
    simp only [term, hd.2]
    ring

theorem nonzero_term {a g : ℂ} {c d : Array2} (hc : Mode a c) (hd : Mode g d)
    (hnc : c ≠ 0) (hnd : d ≠ 0) (hg : g ≠ 0) (D : ℕ) : term c d D ≠ 0 := by
  intro ht
  have hz : c 0 0 * d D 0 = 0 := by
    simpa [term] using congrFun (congrFun (congrFun ht 0) 0) 0
  rw [hd.formula D 0, pow_zero, mul_one] at hz
  exact mul_ne_zero (hc.origin hnc) (mul_ne_zero (pow_ne_zero D hg) (hd.origin hnd)) hz

variable {l : List ℂ} {c : Array2} {k D : ℕ}

theorem Support.nonzero (hs : Support l c k) {a : ℂ} (ha : a ∈ l) : a ≠ 0 := by
  obtain ⟨_, _, _, hn⟩ := hs.shortest.extract hs.step ha
  exact hn

theorem Support.no_kill (hs : Support l c k) {a g : ℂ} (ha : a ∈ l) (hg : g ∈ l)
    (D : ℕ) : ¬ CanKill (a*g) ((1-a)*g) (1-g) (term c c D) := by
  intro h
  obtain ⟨m, hm, hn, _⟩ := hs.shortest.extract hs.step ha
  obtain ⟨n, hm', hn', hg0⟩ := hs.shortest.extract hs.step hg
  have hk := h.filter (m.map inner ++ n.map outer)
  rw [ops_append, ops_outer hs.step, ops_inner hs.step] at hk
  exact nonzero_term hm hm' hn hn' hg0 _ (hk.eq_zero (pure_term hm hm' _))

theorem Support.missing (hs : Support l c k) {x y z : ℂ} (ht : x+y+z = 1)
    (hn : ¬ Matches l.toFinset z x y) (D : ℕ) : CanKill x y z (term c c D) := by
  by_cases hz : z ∈ l
  · have hxy : x+y ≠ 0 := by
      rw [eq_sub_of_add_eq ht]
      exact hs.nonzero (hs.flip _ hz)
    refine ⟨l.map inner, ?_, ?_⟩
    · rw [ops_inner hs.step, hs.shortest.1]
      funext i j k
      simp [term]
    · intro v hv he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      simp only [inner, Form.eval] at he
      apply hn
      refine ⟨List.mem_toFinset.mpr hz, hxy, ?_, ?_⟩
      · have h : x / (x+y) = a := by
          apply (div_eq_iff hxy).mpr
          linear_combination he
        rw [h]
        exact List.mem_toFinset.mpr ha
      · have h : y / (x+y) = 1-a := by
          apply (div_eq_iff hxy).mpr
          linear_combination -he
        rw [h]
        exact List.mem_toFinset.mpr (hs.flip _ ha)
  · refine ⟨l.map outer, ?_, ?_⟩
    · rw [ops_outer hs.step, hs.shortest.1]
      funext i j k
      simp [term]
    · intro v hv he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      simp only [outer, Form.eval] at he
      apply hz
      rw [show z = 1-a by linear_combination -he]
      exact hs.flip _ ha

theorem Matches.swap {S : Finset ℂ} {x y z : ℂ} (h : Matches S x y z) : Matches S x z y := by
  unfold Matches
  rw [add_comm z y]
  exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

theorem Support.cancellation (hs : Support l c k) (hj : Jacobi c D) :
    Cancellation l.toFinset := by
  intro a ha g hg
  by_contra hn
  obtain ⟨h₁, h₂⟩ := not_or.mp hn
  apply hs.no_kill (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hg) D
  apply CanKill.of_cyclic_sum hj.cyclic
  · exact hs.missing (by ring) h₁ D
  · exact hs.missing (by ring) (fun h => h₂ h.swap) D

/-- Leading coefficients of a bracket admitting the two derivations cannot
satisfy Jacobi while remaining nonzero on every diagonal tail. -/
theorem spectral_contradiction (hk : 2 ≤ k) (h : Step c) (hh : Higher c k)
    (ha : Alternating c) (hj : Jacobi c D) (hp : Persistent c) : False := by
  obtain ⟨t, l, hs⟩ := support_of_persistent hk h hh ha hp
  obtain ⟨a, ha⟩ := hs.inhabited
  refine frequency_contradiction hk ⟨a, List.mem_toFinset.mpr ha⟩ ?_ ?_ ?_
    (hs.cancellation (hj.tail t))
  · exact fun _ hmem => hs.nonzero (List.mem_toFinset.mp hmem)
  · exact fun _ hmem => List.mem_toFinset.mpr (hs.flip _ (List.mem_toFinset.mp hmem))
  · exact fun _ hmem => hs.power _ (List.mem_toFinset.mp hmem)

end
end Kourovka1490.Spectral
