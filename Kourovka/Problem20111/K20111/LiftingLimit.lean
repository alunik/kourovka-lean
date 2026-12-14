import K20111.Core
import K20111.Limit

/-! Simultaneous stabilization and exact interpolation in finitely many variables.
Only parameter tuples are passed to the limit; the subgroup is arbitrary. -/
noncomputable section
open MvPowerSeries
namespace K20111.Lifting

variable {ι : Type} {m D : ℕ}

def Good (m : ℕ) (q : ι → G) : Prop := ∀ a, level m (q a)

def Close (n : ℕ) (q' q : ι → G) : Prop :=
  ∀ a, Deep n ((q' a).val - (q a).val)

private theorem slot_limits [Fintype ι] (hm : 2 ≤ m) (u : ℕ → ι → G)
    (hu : ∀ r, Good m (u r)) (hc : ∀ r, Close (m+r) (u (r+1)) (u r)) :
    ∃ q : ι → G, Good m q ∧ ∀ n, ∃ b, ∀ r ≥ b, Close n q (u r) := by
  have h (a : ι) := limitV (fun r => (u r a).val) (fun n =>
    ⟨n, fun r hr => (hc r a).mono (show n ≤ m+r by omega)⟩)
  choose v hv using h
  have good (a : ι) : Deep m (v a - X) := by
    obtain ⟨b, hb⟩ := hv a m
    exact (hb b le_rfl).trans (hu b a)
  let q : ι → G := fun a => ⟨v a, (good a).mono hm⟩
  refine ⟨q, good, fun n => ?_⟩
  choose b hb using fun a => hv a n
  refine ⟨Finset.univ.sup b, fun r hr a => ?_⟩
  exact hb a r (le_trans (Finset.le_sup (f := b) (Finset.mem_univ a)) hr)

/-- If the discrepancy at order D+r can always be raised one step by
changes of order at least m+r, a single parameter tuple realizes the target. -/
theorem interpolate [Fintype ι] (hm : 2 ≤ m) (g : G) (hg : level D g)
    (L : (ι → G) → G) (hL : L 1 = 1)
    (hcont : ∀ q' q n, 2 ≤ n → Good m q' → Good m q → Close n q' q →
      Deep n ((L q').val - (L q).val))
    (hstep : ∀ r q, Good m q → Deep (D+r) (g.val - (L q).val) →
      ∃ q', Good m q' ∧ Close (m+r) q' q ∧ Deep (D+r+1) (g.val - (L q').val)) :
    ∃ q, Good m q ∧ g = L q := by
  let Stage (r : ℕ) := {q : ι → G // Good m q ∧ Deep (D+r) (g.val - (L q).val)}
  have init : Good m (1 : ι → G) := by
    intro a
    change Deep m ((X : V) - X)
    rw [sub_self]
    exact Deep.zero _
  let z : Stage 0 := ⟨1, init, by rw [hL, Nat.add_zero]; exact hg⟩
  have step (r : ℕ) (p : Stage r) :
      ∃ p' : Stage (r+1), Close (m+r) p'.val p.val := by
    obtain ⟨q, hq, hclose, he⟩ := hstep r p.val p.property.1 p.property.2
    exact ⟨⟨q, hq, by rw [← Nat.add_assoc]; exact he⟩, hclose⟩
  let path : ∀ r, Stage r := Nat.rec (motive := Stage) z fun r p => (step r p).choose
  have hc (r : ℕ) : Close (m+r) (path (r+1)).val (path r).val :=
    (step r (path r)).choose_spec
  obtain ⟨q, hq, hlim⟩ := slot_limits hm (fun r => (path r).val)
    (fun r => (path r).property.1) hc
  refine ⟨q, hq, G.ext (deep_all fun n => ?_)⟩
  obtain ⟨b, hb⟩ := hlim (n+2)
  let r := b+n
  have hv := hcont q (path r).val (n+2) (by omega) hq (path r).property.1
    (hb r (by dsimp [r]; omega))
  have hfinal := (path r).property.2
  exact (hfinal.mono (show n ≤ D+r by dsimp [r]; omega)).trans
    (hv.symm.mono (by omega))

end K20111.Lifting
