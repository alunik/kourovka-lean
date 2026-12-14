import K20111.ActionShear
import K20111.Statement
import K20111.Basic

/-! The step over a letter is the unique lift between the two translated charts.
    Its defining square gives the action law and all first-level sections. -/
noncomputable section
open MvPowerSeries
namespace K20111
namespace Blowup

theorem step_exists (g : G) (a : k) :
    ∃ p : k × G, Lifts g.val a p.1 p.2.val := by
  obtain ⟨b,h,hh,H⟩ := lifts_exist g.val g.tangent a
  exact ⟨(b, ⟨h, hh⟩), H⟩

def step (g : G) (a : k) : k × G := (step_exists g a).choose

theorem step_spec (g : G) (a : k) : Lifts g.val a (step g a).1 (step g a).2.val :=
  (step_exists g a).choose_spec

def act : G → List k → List k
  | _, [] => []
  | g, a :: w => (step g a).1 :: act (step g a).2 w

theorem act_lift {g h : G} {a b : k} (H : Lifts g.val a b h.val) (w : List k) :
    act g (a :: w) = b :: act h w := by
  obtain ⟨hb, hh⟩ := lifts_unique (step g a).2.tangent h.tangent (step_spec g a) H
  rw [act, hb, G.ext hh]

theorem act_one (w : List k) : act 1 w = w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [act_lift (lift_one a), ih]

theorem act_mul (g h : G) (w : List k) : act (g*h) w = act g (act h w) := by
  induction w generalizing g h with
  | nil => rfl
  | cons a w ih =>
    have u := step_spec h a
    have v := step_spec g (step h a).1
    rw [act_lift (v.mul u), act_lift u, act_lift v, ih]

def action : G →* Function.End (List k) where
  toFun := act
  map_one' := funext act_one
  map_mul' g h := funext (act_mul g h)

theorem shear_moves (n : ℕ) : ∃ w : List k, act (shear n) w ≠ w := by
  induction n with
  | zero =>
    have H : Lifts (shear 0).val 0 1 (1:G).val := by
      simpa [shear, shift, make] using lift_shift 0 1
    exact ⟨[0], by rw [act_lift H]; simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨0 :: w, by rw [act_lift (lift_shear n)]; simpa using hw⟩

theorem faithful (ht : tailOpen) (g : G) (hg : ∀ w, act g w = w) : g = 1 := by
  have hg' : g ∈ action.ker := MonoidHom.mem_ker.mpr (funext hg)
  by_contra hne
  have hker : action.ker ≠ ⊥ := by
    intro h
    rw [h, Subgroup.mem_bot] at hg'
    exact hne hg'
  obtain ⟨m, _, hm⟩ := ht action.ker inferInstance hker
  obtain ⟨w, hw⟩ := shear_moves m
  have hm' := hm (shear m) ((shear_level m : Deep (m+2) _).mono (by omega))
  have hm'' : action (shear m) = 1 := MonoidHom.mem_ker.mp hm'
  exact hw (congrFun hm'' w)

end Blowup
open Blowup

theorem tree (h : tailOpen) : SelfSimilar G := by
  refine ⟨act, act_one, act_mul, fun _ => rfl,
    fun g a => ⟨_, _, act_lift (step_spec g a)⟩, faithful h, ?_⟩
  intro a b
  have he := act_lift (lift_shift a (b-a)) []
  rw [add_sub_cancel, act_one] at he
  exact ⟨_, he⟩

end K20111
