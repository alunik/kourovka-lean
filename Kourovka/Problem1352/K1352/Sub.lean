import K1352.Forest
import Mathlib.Data.Nat.Basic
namespace K1352
theorem triangular {X Y : Type} (b : Y) (rank : X → ℕ) (p : X → (X → Y) → Y)
    (hp : ∀ x a a', (∀ z, rank z < rank x → a z = a' z) → p x a = p x a') :
    ∃ f : X → Y, ∀ x, f x = p x f := by
  let g : ℕ → X → Y := Nat.rec (fun _ => b) (fun _ h x => p x h)
  have hh : ∀ n x, rank x < n → ∀ m, rank x < m → g n x = g m x := by
    intro n
    induction n with
    | zero => intro x hx; exact False.elim (Nat.not_lt_zero _ hx)
    | succ n ih =>
      intro x hx m hm
      cases m with
      | zero => exact False.elim (Nat.not_lt_zero _ hm)
      | succ m =>
        apply hp
        intro z hz
        exact ih z (Nat.lt_of_lt_of_le hz (Nat.le_of_lt_succ hx)) m
          (Nat.lt_of_lt_of_le hz (Nat.le_of_lt_succ hm))
  refine ⟨fun x => g (rank x + 1) x, fun x => ?_⟩
  apply hp
  intro z hz
  exact hh _ _ hz _ (Nat.lt_succ_self _)

namespace Forest
variable {I X Y : Type} {T : I → Theory} (F : Forest T X)
noncomputable section
open Classical
def lift (i : I) (B : Model (T i) Y) (a : X → Y) := (F.free i B a).choose
theorem lift_pres (i : I) (B : Model (T i) Y) (a : X → Y) :
    Pres (F.m i) B (F.lift i B a) := (F.free i B a).choose_spec.1
theorem lift_at (i : I) (B : Model (T i) Y) (a : X → Y) {x : X}
    (hx : F.root x ≠ some i) : F.lift i B a x = a x := (F.free i B a).choose_spec.2 x hx
theorem subst_exists (a : ℕ → X) : ∃ f, Endo F.m f ∧ ∀ n, f (F.v n) = a n := by
  let n : X → ℕ := Function.invFun F.v
  let p (x : X) (g : X → X) := (F.root x).elim (a (n x)) fun i => F.lift i (F.m i) g x
  have hp : ∀ x g g', (∀ z, F.ht z < F.ht x → g z = g' z) → p x g = p x g' := by
    intro x g g' h
    unfold p
    cases hr : F.root x with
    | none => rfl
    | some i =>
      apply F.det hr (F.lift_pres i (F.m i) g) (F.lift_pres i (F.m i) g')
      intro y hy
      rw [F.lift_at _ _ _ (F.alien hr hy), F.lift_at _ _ _ (F.alien hr hy)]
      exact h y (F.lower hy)
  obtain ⟨f,hf⟩ := triangular (F.v 0) F.ht p hp
  refine ⟨f, fun i => ?_, fun k => ?_⟩
  · have eq : f = F.lift i (F.m i) f := by
      funext x
      by_cases hx : F.root x = some i
      · exact (hf x).trans (by simp [p, hx])
      · exact (F.lift_at _ _ _ hx).symm
    rw [eq]
    exact F.lift_pres i (F.m i) f
  · exact (hf _).trans (by simp [p, F.vroot, n, Function.leftInverse_invFun F.vinj k])

def sub (a : ℕ → X) : X → X := (F.subst_exists a).choose
theorem endo_sub (a : ℕ → X) : Endo F.m (F.sub a) := (F.subst_exists a).choose_spec.1
@[simp] theorem sub_v (a : ℕ → X) (n : ℕ) : F.sub a (F.v n) = a n :=
  (F.subst_exists a).choose_spec.2 n
theorem ext_endo {f g : X → X} (hf : Endo F.m f) (hg : Endo F.m g)
    (h : ∀ n, f (F.v n) = g (F.v n)) : f = g := by
  funext x
  induction x using (measure F.ht).wf.induction with
  | h x ih =>
    cases hr : F.root x with
    | none => obtain ⟨n,rfl⟩ := F.isVar _ hr; exact h n
    | some i => exact F.det hr (hf i) (hg i) fun y hy => ih y (F.lower hy)

def real (u : F.Unary) (a : X) := F.sub (fun _ => a) u.val

theorem var_support (n : ℕ) (s : Set ℕ) : F.supported (F.v n) s ↔ n ∈ s := by
  refine ⟨fun h => ?_, fun h _ _ _ _ he => he n h⟩
  by_contra hn
  have eq := h _ _ (F.endo_sub (fun _ => F.v 0))
    (F.endo_sub (fun j => if j = n then F.v 1 else F.v 0)) (by
      intro j hj
      simp [show j ≠ n from fun e => hn (e ▸ hj)])
  simp [F.vinj.eq_iff] at eq

def names (i : I) (x : X) : Finset X := if F.root x = some i then F.kids x else {x}
theorem names_det {i : I} {B : Model (T i) Y} {f g : X → Y} {x : X}
    (hf : Pres (F.m i) B f) (hg : Pres (F.m i) B g)
    (h : ∀ y ∈ F.names i x, f y = g y) : f x = g x := by
  unfold names at h
  split at h
  · exact F.det (by assumption) hf hg h
  · exact h x (Finset.mem_singleton_self _)
theorem names_map {f : X → X} (hf : Endo F.m f) (i : I) (x w : X)
    (hw : w ∈ F.names i (f x)) : ∃ y ∈ F.names i x, w ∈ F.names i (f y) := by
  have aux : ∃ a b : X → X, Pres (F.m i) (F.m i) a ∧ Pres (F.m i) (F.m i) b ∧
      (∀ z, F.root z ≠ some i → z ≠ w → a z = b z) ∧ a (f x) ≠ b (f x) := by
    unfold names at hw
    split at hw
    · exact F.ess (by assumption) hw
    · rename_i h
      have e := Finset.mem_singleton.mp hw
      subst w
      let a := fun _ : X => F.v 0
      let b := fun z => if z = f x then F.v 1 else F.v 0
      refine ⟨_,_,F.lift_pres i (F.m i) a, F.lift_pres i (F.m i) b,?_,?_⟩
      · intro z hz he
        rw [F.lift_at i _ a hz, F.lift_at i _ b hz]
        simp [a,b,he]
      · rw [F.lift_at _ _ _ h, F.lift_at _ _ _ h]
        simp [a,b,F.vinj.eq_iff]
  obtain ⟨a,b,ha,hb,hz,he⟩ := aux
  by_contra h
  apply he
  apply F.names_det (ha.comp (hf i)) (hb.comp (hf i))
  intro y hy
  apply F.names_det ha hb
  intro z hzz
  apply hz
  · unfold names at hzz
    split at hzz
    · exact F.alien (by assumption) hzz
    · rw [Finset.mem_singleton.mp hzz]; assumption
  · exact fun e => h ⟨y, hy, e ▸ hzz⟩
end
end Forest
end K1352
