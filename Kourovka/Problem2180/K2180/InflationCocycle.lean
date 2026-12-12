import K2180.InflationSheets
import K2180.InflationTint

/-! The action of each positive isotropy group is transported to the two
oriented halves by the paths chosen in InflationSheets. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace K2180.Inflation
open Sheets Filter Topology Set
open scoped Classical

variable {G : Subgroup Perm}

theorem Signed.cont {f : Perm} (s : Signed f) : Continuous f := by
  rcases s with a|a
  · exact a.monotone.continuous_of_surjective f.surjective
  · have hm : Monotone (fun t => -f t) := fun _ _ k => neg_le_neg (a.antitone k)
    have hu := hm.continuous_of_surjective (fun x => ⟨f.symm (-x),by simp⟩)
    simpa using hu.neg

def LocalId (g : G) (p : ℝ) := g.val =ᶠ[𝓝 p] id

namespace Sheets

theorem mul_val (g h : G) (x : ℝ) : (g * h).val x = g.val (h.val x) := rfl
theorem inv_val (g : G) (x : ℝ) : (g⁻¹).val x = g.val.symm x := rfl
theorem one_val (x : ℝ) : (1:G).val x = x := rfl

theorem fix_pos {g : G} {p : Head} (h : move g p = p) : pos g := by
  have b : (rev g ^^ p.2) = p.2 := congrArg Prod.snd h
  apply pos_rev.mp
  cases eg : rev g <;> cases ep : p.2 <;> simp_all

theorem local_move (s : SignedGroup G) {g : G} {p : Head}
    (h : LocalId g p.1) : move g p = p := by
  have hh : g.val =ᶠ[𝓝 p.1] id := h
  have hf : g.val p.1 = p.1 := hh.eq_of_nhds
  have hp : pos g := by
    rcases s g with a|a
    · exact a
    obtain ⟨b,pb,hb⟩ := (eventually_mem_set.mpr
      (show Ioi p.1 ∈ 𝓝[>] p.1 from self_mem_nhdsWithin) |>.and
      (hh.filter_mono nhdsWithin_le_nhds)).exists
    have b' := a (show p.1 < b from pb)
    exact False.elim ((show p.1 < b from pb).asymm (by simpa only [hf,hb,id_eq] using b'))
  unfold move
  rw [hf,rev_pos hp]; simp

variable (s : SignedGroup G)

def stab (p : Head) : Subgroup G where
  carrier := {g | move g p = p}
  one_mem' := move_one p
  mul_mem' {a b} ha hb := by
    change move b p = p at hb
    change move (a*b) p = p
    rw [move_mul s,hb]
    exact ha
  inv_mem' {a} ha := by
    change move a p = p at ha
    calc
      move a⁻¹ p = move a⁻¹ (move a p) := congrArg _ ha.symm
      _ = p := by rw [← move_mul s,inv_mul_cancel,move_one]

def realAct (p : Head) : Act (stab s p) ℝ :=
  MonoidHom.mk' (fun a => {
    toEquiv := a.val.val
    map_rel_iff' := (fix_pos (g := a.val) (p := p) a.property).le_iff_le
  } : stab s p → ℝ ≃o ℝ) (fun _ _ => OrderIso.ext (funext fun _ => rfl))

theorem realAct_fix (p : Head) (a : stab s p) : realAct s p a p.1 = p.1 :=
  congrArg Prod.fst (show move a.val p = p from a.property)

variable [Countable G]

def fiber (p : Head) : Tinted (realAct s p) p.1 :=
  Classical.choice (tinted _ _ (realAct_fix s p))

def run (p : Head) (g : G) : ℚ ≃o ℚ :=
  if h : g ∈ stab s p then (fiber s p).act ⟨g,h⟩ else 1

theorem run_at {p : Head} {g : G} (h : move g p = p) :
    run s p g = (fiber s p).act ⟨g,h⟩ :=
  dite_eq_left (show g ∈ stab s p from h)

theorem run_mul {p : Head} {a b : G} (ha : move a p = p) (hb : move b p = p) :
    run s p (a*b) = run s p a * run s p b := by
  have hab : move (a*b) p = p := by rw [move_mul s,hb,ha]
  rw [run_at s hab,run_at s ha,run_at s hb]
  exact map_mul (fiber s p).act (⟨a,ha⟩ : stab s p) ⟨b,hb⟩

theorem run_one (p : Head) : run s p 1 = 1 := by
  rw [run_at s (move_one p)]
  exact map_one (fiber s p).act

theorem run_id {p : Head} {g : G} (hg : LocalId g p.1) :
    run s p g = 1 := by
  have h := local_move s (p := p) hg
  rw [run_at s h]
  exact (fiber s p).kernel ⟨g,h⟩ hg

theorem run_vivid {p : Head} {g : G} (hg : ¬ LocalId g p.1)
    (hp : move g p = p) : Vivid (run s p g) := by
  rw [run_at s hp]
  exact (fiber s p).vivid ⟨g,hp⟩ hg

include s in
theorem conjugate_id (a g : G) (x : ℝ) :
    LocalId (a⁻¹*g*a) x ↔ LocalId g (a.val x) := by
  unfold LocalId
  constructor
  · intro h
    have ht : Tendsto (a⁻¹).val (𝓝 (a.val x)) (𝓝 x) := by
      simpa only [inv_val,Equiv.symm_apply_apply] using
        (Signed.cont (f := (a⁻¹).val) (s _)).tendsto (a.val x)
    filter_upwards [ht.eventually h] with z hz
    simp only [mul_val,inv_val,Equiv.apply_symm_apply,id_eq] at hz
    exact a.val.symm.injective hz
  · intro h
    filter_upwards [((Signed.cont (f := a.val) (s _)).tendsto x).eventually h] with z hz
    simp only [id_eq] at hz
    simp only [mul_val,inv_val,hz,Equiv.symm_apply_apply,id_eq]

include s in
theorem loop_id {g : G} {p : Head} (h : move g p = p) :
    LocalId (loop g p) (origin G p).1 ↔ LocalId g p.1 := by
  have he : (path G p).val (origin G p).1 = p.1 := congrArg Prod.fst (path_eq s p)
  unfold loop
  rw [h,conjugate_id s,he]

end Sheets

structure Cocycle (G : Subgroup Perm) where
  u : G → Head → ℚ ≃o ℚ
  unit : ∀ p, u 1 p = 1
  prod : ∀ g h p, u (g*h) p = u g (move h p) * u h p
  local_id : ∀ {g : G} {p : Head}, LocalId g p.1 → u g p = 1
  grid : ∀ {j : G}, Grid j.val → ∀ p, u j p = 1

def Cocycle.Full (C : Cocycle G) :=
  ∀ (g : G) (p : Head), move g p = p → ¬ LocalId g p.1 → Vivid (C.u g p)

def plain (G : Subgroup Perm) : Cocycle G where
  u _ _ := 1
  unit _ := rfl
  prod _ _ _ := (mul_one _).symm
  local_id _ := rfl
  grid _ _ := rfl

variable [Countable G] (s : SignedGroup G)

def colored : Cocycle G where
  u g p := run s (origin G p) (loop g p)
  unit p := by
    have h : loop (1:G) p = 1 := by unfold loop; rw [move_one,mul_one,inv_mul_cancel]
    rw [h,run_one]
  prod g h p := by
    have k := loop_fix s g (move h p)
    rw [origin_eq s] at k
    rw [origin_eq s,loop_mul s,run_mul s k (loop_fix s h p)]
  local_id {g p} h := run_id s ((loop_id s (local_move s h)).mpr h)
  grid {j} h p := by rw [loop_grid s j h,run_one]

theorem full : (colored s).Full := by
  intro g p hp hg
  exact run_vivid s (fun h => hg ((loop_id s hp).mp h)) (loop_fix s g p)

#print axioms full
end K2180.Inflation
