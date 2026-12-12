import K2180.RecursionPhysical

/-!
# Binary correction storage in an actual open interval

The generic bridge supplies correction exponents zero and one. Delete
zero entries. For an arbitrary separated family of remaining correction
charts we install a shift and any countable collection of terminal slots
inside the unit interval. The map starts at the identity if all terminals
are initially identity. All changes are confined to finite descendants.
-/
namespace K2180.Recursion
open Set
noncomputable section

variable {α β : Type*}

/-- The correction shift lives in the negative part of the chart of
the unit interval. Disjoint terminal slots are in its positive part. -/
def inner : Chart := small.comp (Chart.interval (-2) (-1) (by norm_num))

def spare (n : ℕ) : Chart :=
  small.comp (Chart.interval (n:ℝ) (n+1) (by linarith))

theorem spare_sep : Separated spare := by
  intro n m x y h
  let d (k : ℕ) := Chart.interval (k:ℝ) (k+1) (by linarith)
  have h' : d n x = d m y := small.inj h
  have hx : (n:ℝ) < d n x ∧ d n x < n+1 := Chart.interval_mem _ _ _ _
  have hy : (m:ℝ) < d m y ∧ d m y < m+1 := Chart.interval_mem _ _ _ _
  rcases lt_trichotomy n m with a | a | a
  · have hn : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
    linarith
  · exact a
  · have hm : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith

theorem spare_outside (n : ℕ) (x : ℝ) : spare n x ∉ range inner := by
  rintro ⟨y,h⟩
  let d := Chart.interval (-2) (-1) (by norm_num)
  let e := Chart.interval (n:ℝ) (n+1) (by linarith)
  have h' : d y = e x := small.inj h
  have ha : -2 < d y ∧ d y < -1 := Chart.interval_mem _ _ _ _
  have hb : (n:ℝ) < e x ∧ e x < n+1 := Chart.interval_mem _ _ _ _
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem small_mem (x : ℝ) : small x ∈ Ioo (0:ℝ) 1 := Chart.interval_mem _ _ _ x

theorem inner_mem (x : ℝ) : inner x ∈ Ioo (0:ℝ) 1 := small_mem _

theorem spare_mem (n : ℕ) (x : ℝ) : spare n x ∈ Ioo (0:ℝ) 1 := small_mem _

/-- Concrete and independent of the eventual terminal contents. -/
def pack {c : α → Chart} (hc : Separated c) (i : β → ℕ) (hi : Function.Injective i) :
    Frame α β :=
  Frame.initial inner (t := fun j => spare (i j)) hc
    (fun _ _ _ _ h => hi (spare_sep h)) (fun _ _ => spare_outside _ _)

theorem pack_inside {c : α → Chart} (hc : Separated c) {i : β → ℕ}
    (hi : Function.Injective i) (a : ℕ × α) (x : ℝ) :
    (pack hc i hi).E a x ∈ Ioo (0:ℝ) 1 := by
  change layer (shift inner) (inner.comp small) a.1 (c a.2 x) ∈ _
  rw [shifted]
  exact inner_mem _

theorem pack_fixed {c : α → Chart} (hc : Separated c) {i : β → ℕ}
    (hi : Function.Injective i) (p : β → Line) {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) :
    (Record.start (pack hc i hi) p).q x = x ∧ (pack hc i hi).S x = x := by
  have a : x ∉ range inner := by
    rintro ⟨u,rfl⟩
    exact hx (inner_mem _)
  refine ⟨(pack hc i hi).tower.solve_else p ?_ ?_, inner.put_off _ a⟩
  · rintro ⟨j,y,rfl⟩
    exact hx (pack_inside hc hi j y)
  · rintro ⟨j,y,rfl⟩
    exact hx (spare_mem (i j) y)

theorem paste_id {c : α → Chart} (hc : Separated c) :
    paste hc (fun _ => 1) = 1 := by
  ext x
  by_cases hx : Hit c x
  · obtain ⟨i,y,rfl⟩ := hx
    rw [paste_on]
    rfl
  · exact paste_off hc (fun _ => 1) hx

theorem empty_start (f : Frame α β) :
    (Record.start f (fun _ => 1)).q = 1 ∧ (Record.start f (fun _ => 1)).M = 1 := by
  simp only [Record.start,solve_one,paste_id,and_self]

/-- Every separated family of active charts has storage for an
arbitrary countable set of terminals. No existence of a recursively
defined function, layout or special class of coordinates is assumed. -/
theorem storage {c : α → Chart} (hc : Separated c) (β : Type*) [Countable β] :
    ∃ f : Frame α β, f.c = c ∧
      (∀ j x, f.t j x ∈ Ioo (0:ℝ) 1) ∧
      (∀ p x, x ∉ Ioo (0:ℝ) 1 → (Record.start f p).q x = x ∧ f.S x = x) ∧
      (∀ p, (Record.start f p).Good) ∧
      ∀ p a, Relation.ReflTransGen Record.Step (Record.start f p) a → a.Good := by
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat β
  exact ⟨pack hc i hi,rfl,(fun j x => spare_mem (i j) x),
    (fun p _ hx => pack_fixed hc hi p hx),
    Record.start_good _,
    fun p _ s => (Record.start_good _ p).steps s⟩

#print axioms storage
#print axioms Record.stable
#print axioms real_storage
#print axioms empty_start
#print axioms Tower.revise

end
end K2180.Recursion
