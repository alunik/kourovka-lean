import K2180.RecursionInsert

/-!
# Recovery of a self-referential stack and its revisions

A level is a family of charts indexed by the active correction fibers.
All nonnegative levels, and independently many terminal slots, are
installed inside one parameter. Off those charts a *lifted* parameter
and its extracted entry may both retain nontrivial baseline values.
-/

namespace K2180.Recursion
open Set
noncomputable section

variable {α β : Type*} {e : ℕ × α → Chart} {t : β → Chart} {S : Line}

structure Tower (e : ℕ × α → Chart) (t : β → Chart) (S : Line) : Prop
    extends Setup e t where
  step : ∀ n i x, S (e (n,i) x) = e (n+1,i) x
  quiet : ∀ j x, S (t j x) = t j x

namespace Tower

variable (h : Tower e t S)

include h in
theorem first_sep : Separated (fun i => e (0,i)) :=
  fun _ _ _ _ a => congrArg Prod.snd (h.calls a)

/-- Put one copy on each active fiber of the zeroth level. -/
def entry (q : Line) : Line := paste h.first_sep (fun _ => q)

theorem entry_on (q : Line) (i : α) (x : ℝ) :
    h.entry q (e (0,i) x) = e (0,i) (q x) := paste_on h.first_sep _ i x

theorem entry_off (q : Line) {x : ℝ} (hx : ¬ Hit (fun i => e (0,i)) x) :
    h.entry q x = x := paste_off h.first_sep _ hx

theorem entry_high (q : Line) (n : ℕ) (i : α) (x : ℝ) :
    h.entry q (e (n+1,i) x) = e (n+1,i) x := by
  apply h.entry_off
  rintro ⟨j,y,eq⟩
  exact Nat.succ_ne_zero n (congrArg Prod.fst (h.calls eq).symm)

theorem entry_quiet (q : Line) (j : β) (x : ℝ) :
    h.entry q (t j x) = t j x := by
  apply h.entry_off
  rintro ⟨i,y,eq⟩
  exact h.apart (0,i) j y x eq

/-- Off the first-level families a finite-address substitution fixes each point. -/
theorem solve_else (p : β → Line) {x : ℝ} (he : ¬ Hit e x) (ht : ¬ Hit t x) :
    solve h.toSetup p x = x := by
  apply solve_off
  rintro ⟨⟨w,j⟩,y,eq⟩
  cases w with
  | nil => exact ht ⟨j,y,eq⟩
  | cons i w => exact he ⟨i,_,eq⟩

/-- The full-line commutator calculation for a freshly pasted tower. -/
theorem extract (p : β → Line) :
    let q := solve h.toSetup p
    q * S * q⁻¹ * S⁻¹ = h.entry q := by
  let q := solve h.toSetup p
  have sol : Solution e t p q := solves h.toSetup p
  have a : q * S = h.entry q * S * q := by
    ext x
    change q (S x) = h.entry q (S (q x))
    by_cases he : Hit e x
    · obtain ⟨⟨n,i⟩,y,rfl⟩ := he
      rw [h.step,sol.call,sol.call,h.step,h.entry_high]
    by_cases ht : Hit t x
    · obtain ⟨j,y,rfl⟩ := ht
      rw [h.quiet,sol.terminal,h.quiet,h.entry_quiet]
    rw [show q x = x from h.solve_else p he ht]
    by_cases ha : Hit (fun i => e (0,i)) (S x)
    · obtain ⟨i,y,hy⟩ := ha
      rw [← hy,sol.call,h.entry_on]
    rw [h.entry_off q ha]
    apply h.solve_else
    · rintro ⟨⟨n,i⟩,y,hy⟩
      cases n with
      | zero => exact ha ⟨i,y,hy⟩
      | succ n =>
        rw [← h.step] at hy
        exact he ⟨(n,i),y,S.injective hy⟩
    · rintro ⟨j,y,hy⟩
      exact ht ⟨j,y,S.injective ((h.quiet j y).trans hy)⟩
  change q * S * q⁻¹ * S⁻¹ = h.entry q
  rw [a]
  group

end Tower

/-- Disjoint movement loci suffice for exact commutation. -/
theorem commute_of_pointwise (a b : Line) (h : ∀ x, a x = x ∨ b x = x) :
    a * b = b * a := by
  ext x
  change a (b x) = b (a x)
  by_cases ha : a x = x
  · rw [ha]
    rcases h (b x) with hv | hv
    · exact hv
    · rw [b.injective hv,ha]
  · have hb := (h x).resolve_left ha
    rw [hb]
    exact ((h (a x)).resolve_left (fun he => ha (a.injective he))).symm

/-- This record keeps only open chart identities and one global equation.
It imposes no restriction at the boundary of a chart or an accumulation point. -/
structure Stored (e : ℕ × α → Chart) (t : β → Chart) (S : Line)
    (p : β → Line) (q K : Line) : Prop extends Solution e t p q where
  extract : q * S * q⁻¹ * S⁻¹ = K
  first : ∀ i x, K (e (0,i) x) = e (0,i) (q x)
  high : ∀ n i x, K (e (n+1,i) x) = e (n+1,i) x
  quiet : ∀ j x, K (t j x) = t j x

namespace Tower

variable (h : Tower e t S)

theorem store (p : β → Line) :
    Stored e t S p (solve h.toSetup p) (h.entry (solve h.toSetup p)) where
  toSolution := solves h.toSetup p
  extract := h.extract p
  first := h.entry_on _
  high := h.entry_high _
  quiet := h.entry_quiet _

variable {p : β → Line} {q K : Line}

theorem ratio_commutes (old : Stored e t S p q K) (r : β → Line) :
    S * solve h.toSetup r * S⁻¹ * K = K * (S * solve h.toSetup r * S⁻¹) := by
  apply commute_of_pointwise
  intro x
  obtain ⟨y,rfl⟩ := S.surjective x
  change S (solve h.toSetup r (S.symm (S y))) = S y ∨ K (S y) = S y
  rw [S.symm_apply_apply]
  by_cases he : Hit e y
  · obtain ⟨⟨n,i⟩,a,rfl⟩ := he
    right
    rw [h.step,old.high]
  by_cases ht : Hit t y
  · obtain ⟨j,a,rfl⟩ := ht
    right
    rw [h.quiet,old.quiet]
  left
  rw [h.solve_else r he ht]

/-- Output ratio of the new extracted map against the old one. -/
def adjust (p p' : β → Line) (K : Line) : Line :=
  h.entry (solve h.toSetup (fun j => p' j * (p j)⁻¹)) * K

theorem revise (old : Stored e t S p q K) (p' : β → Line) :
    Stored e t S p' (change h.toSetup p p' q) (h.adjust p p' K) where
  toSolution := change_solution h.toSetup p' old.toSolution
  extract := by
    let r := fun j => p' j * (p j)⁻¹
    let R := solve h.toSetup r
    have hE : R * S * R⁻¹ * S⁻¹ = h.entry R := h.extract r
    have hc : S * R * S⁻¹ * K = K * (S * R * S⁻¹) := h.ratio_commutes old r
    change R * q * S * (R * q)⁻¹ * S⁻¹ = h.entry R * K
    calc
      _ = R * (q * S * q⁻¹ * S⁻¹) * (S * R * S⁻¹)⁻¹ := by group
      _ = R * (S * R * S⁻¹)⁻¹ * K := by
        rw [old.extract]
        have hh : K * (S * R * S⁻¹)⁻¹ = (S * R * S⁻¹)⁻¹ * K :=
          (Commute.inv_left_iff.mpr (show Commute (S * R * S⁻¹) K from hc)).symm
        rw [mul_assoc,hh,← mul_assoc]
      _ = _ := by rw [← hE]; group
  first i x := by
    let R := solve h.toSetup (fun j => p' j * (p j)⁻¹)
    change h.entry R (K (e (0,i) x)) = e (0,i) (R (q x))
    rw [old.first,h.entry_on]
  high n i x := by
    change h.entry _ (K (e (n+1,i) x)) = _
    rw [old.high,h.entry_high]
  quiet j x := by
    change h.entry _ (K (t j x)) = _
    rw [old.quiet,h.entry_quiet]

end Tower

end
end K2180.Recursion
