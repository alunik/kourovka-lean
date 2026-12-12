import Caprace.ProbePast

/-! A comparison on fresh coordinates after the last reuse. -/

noncomputable section
open scoped Classical
open Finset

namespace Caprace.Probe.Query

variable {I : Type} {n R k t m N : ℕ} {σ : ℕ → Bool}
variable (Q : Query I n R k σ) (h : t ≤ k) (u : List (Signed I))
    (r : Fin m → Ray (width n σ) k) (x : Ray (width n σ) k)

private theorem active_subset {D E : Forest n R}
    (he : (traceWord (Q.law D) x u).map (splitRecord (trunc h) (suffix h)) =
      (traceWord (Q.law E) x u).map (splitRecord (trunc h) (suffix h))) :
    Q.active h u D x ⊆ Q.active h u E x := by
  rintro j ⟨v,hv,i,rfl⟩
  have hh := List.mem_map_of_mem (f := splitRecord (trunc h) (suffix h)) hv
  rw [he] at hh
  obtain ⟨w,hw,hwv⟩ := List.mem_map.mp hh
  refine ⟨w,hw,i,?_⟩
  exact congrArg (fun z : Signed ((I × Ray (width n σ) t) × Ray (width n (tailSeq σ t)) (k-t)) =>
    (⟨i,z.1.1,trunc i.isLt.le z.1.2⟩ : SKey I n σ h)) hwv.symm

private theorem recover {D E : Forest n R} (hd : Q.Clear (t := t) u r D x)
    (he : Q.Clear (t := t) u r E x)
    (hv : Q.current h u D x = Q.current h u E x)
    (g : SKey I n σ h → ForestValue n)
    (hgd : (Q.pairs h u D x).Agrees D g)
    (hge : (Q.pairs h u E x).Agrees E g) :
    Q.pairs h u D x = Q.pairs h u E x := by
  have h₁ := (Q.replay h u r D x hd g hgd).2
  have h₂ := (Q.replay h u r E x he g hge).2
  rw [hv] at h₁
  have hh := h₁.symm.trans h₂
  have ha := Set.Subset.antisymm (Q.active_subset h u x hh) (Q.active_subset h u x hh.symm)
  unfold pairs
  rw [ha]

def event (b : ℕ) (z : Forest n R × Ray (width n σ) k) :=
  Q.before u r b z ∧ Q.returned u z.1 z.2 ∧ Q.Clear (t := b) u r z.1 z.2

theorem replay_cell (v : List (Signed (I × Ray (width n σ) t))) :
    FreshReplay
      (fun D => Q.current h u D x = v ∧ Q.event u r t (D,x))
      (fun D => Q.current h u D x = v ∧ Q.before u r t (D,x))
      (fun g => plays h x g v)
      (fun D => Q.pairs h u D x) where
  past := by
    rintro D E ⟨hd,⟨hold,hprev⟩,_,hc⟩ ha
    obtain ⟨h₁,h₂,h₃⟩ := Q.past_unchanged h u r D E x
      (fun a hp => ha a (Q.untouched h u r D x hc a hp))
    refine ⟨h₂.trans hd,fun j => (h₁ j).trans (hold j),?_⟩
    intro b hb
    exact h₃ b (by omega) (hprev b hb)
  replay := by
    rintro D g ⟨hv,_,hr,hc⟩ hg
    rw [← hv]
    exact (Q.replay h u r D x hc g hg).1.trans (congrArg (suffix h) hr)
  recover := by
    rintro D E g ⟨hd,_,_,hc⟩ ⟨he,_,_,hc'⟩ hg hg'
    exact Q.recover h u r x hc hc' (hd.trans he.symm) g hg hg'

private theorem recast {A : Type*} {a b : Fintype A} {P : A → Prop} {c : ℝ}
    (h : @uProb A a P ≤ c) : @uProb A b P ≤ c := by
  rw [Subsingleton.elim b a]
  exact h

include h in
/-- Replay only the levels from t onward in an independent tower. We use
the residual word to partition the earlier exposure histories. -/
theorem window [Fintype I] (hn : 401 ≤ n+1) (hr : Red u)
    (hne : u ≠ []) (hl : u.length ≤ N) :
    uProb (fun z : Forest n R × Ray (width n σ) k =>
      Q.before u r t z ∧ Q.returned u z.1 z.2 ∧ Q.Clear (t := t) u r z.1 z.2) ≤
    uProb (Q.before u r t) * (towerCoeff (Rates.θ (n+1)) N * Rates.β (n+1) ^ (k-t)) := by
  apply uProb_prod_bound
  intro x
  let code (D : Forest n R) := Q.current h u D x
  let S := univ.image code
  let hist (D : Forest n R) : ↥S := ⟨code D, Finset.mem_image_of_mem _ (mem_univ D)⟩
  refine uProb_fresh_fibers (J := SKey I n σ h) hist
    (fun D => Q.event u r t (D,x)) (fun D => Q.before u r t (D,x)) _ ?_
  intro v
  refine ⟨fun g => plays h x g v.val, fun D => Q.pairs h u D x, ?_, ?_⟩
  · have e (D : Forest n R) : hist D = v ↔ Q.current h u D x = v.val := Subtype.ext_iff
    simp only [e]
    exact Q.replay_cell h u r x v.val
  · obtain ⟨D,_,hd⟩ := Finset.mem_image.mp v.property
    rw [← hd]
    exact recast (Q.plays_bound h u D x hn hr hne hl)

end Caprace.Probe.Query
