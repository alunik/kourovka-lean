import K725.Transport
import K725.Normal
import Mathlib.Tactic.FinCases

namespace K725
noncomputable section

abbrev F := FreeGroup (Fin 3)
abbrev X : F := FreeGroup.of 0

theorem has_rep {n : ℕ} (r : FreeGroup (Fin n)) : ∃ w : Raw n, FreeGroup.mk w = r :=
  Quot.exists_rep r

def rep {n : ℕ} (r : FreeGroup (Fin n)) := Classical.choose (has_rep r)

@[simp] theorem mk_rep {n : ℕ} (r : FreeGroup (Fin n)) : FreeGroup.mk (rep r) = r :=
  Classical.choose_spec (has_rep r)

def prefixOp (r : F) : Raw 4 :=
  rep (FreeGroup.lift (fun i : Fin 3 => FreeGroup.of (Fin.succ i)) r * FreeGroup.of 0)

def ops (L : List F) := L.flatMap fun r => [prefixOp r, prefixOp r⁻¹]

theorem value_prefix {A : Type} [Group A] (r : F) (a : Fin 4 → A) :
    value a (prefixOp r) = FreeGroup.lift (fun i : Fin 3 => a i.succ) r * a 0 := by
  have he : (FreeGroup.lift a).comp
      (FreeGroup.lift (fun i : Fin 3 => FreeGroup.of (Fin.succ i))) =
      FreeGroup.lift (fun i : Fin 3 => a i.succ) := by
    ext i
    simp
  simp only [value, prefixOp, mk_rep, map_mul, FreeGroup.lift_apply_of]
  exact congrArg (· * a 0) (DFunLike.congr_fun he r)

def spanWords (L : List F) : Set F := {x | Built (ops L) FreeGroup.of x}

theorem translate {L : List F} {r : F} (hr : r ∈ L) (a : Fin 3 → F)
    (ha : ∀ i, a i ∈ spanWords L) (e : F) (he : e ∈ spanWords L) :
    FreeGroup.lift a r * e ∈ spanWords L ∧ (FreeGroup.lift a r)⁻¹ * e ∈ spanWords L := by
  let v : Fin 4 → F := Fin.cons e a
  have hv : ∀ i, Built (ops L) FreeGroup.of (v i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => exact ha i
  have aux (b : F) (hb : prefixOp b ∈ ops L) : FreeGroup.lift a b * e ∈ spanWords L := by
    have h := Built.op _ hb v hv
    rw [value_prefix] at h
    exact h
  rw [← map_inv]
  exact ⟨aux r (List.mem_flatMap.mpr ⟨r,hr,by simp⟩),
    aux r⁻¹ (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)⟩

theorem positive (L : List F) (hsq : X^2 ∈ L) (w : F)
    (hw : w ∈ Subgroup.normalClosure {r | r ∈ L}) :
    w * X ∈ spanWords L := by
  have gen (i : Fin 3) : FreeGroup.of i ∈ spanWords L := Built.var i
  refine normal (spanWords L) gen ?_ {r | r ∈ L} ?_ w hw X (gen 0)
  · intro a ha e he
    simpa only [X, map_pow, FreeGroup.lift_apply_of] using
      translate hsq (fun _ => a) (fun _ => ha) e he
  · intro r hr e he
    have hid : FreeGroup.lift (FreeGroup.of : Fin 3 → F) = MonoidHom.id F := by
      ext i
      simp
    simpa only [hid, MonoidHom.id_apply] using
      translate (L := L) (r := r) hr FreeGroup.of gen e he

theorem invariant {A : Type} [Group A] {L : List F} (S : Set A)
    (hS : ∀ r ∈ L, ∀ a : Fin 3 → A, (∀ i, a i ∈ S) → FreeGroup.lift a r = 1)
    {v : Fin 3 → A} (hv : ∀ i, v i ∈ S) {x : A} (h : Built (ops L) v x) : x ∈ S := by
  induction h with
  | var i => exact hv i
  | op b hb a ha ih =>
    obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
    have h1 := hS r hr (fun i => a i.succ) (fun i => ih i.succ)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp only [value_prefix, map_inv, h1, inv_one, one_mul] <;>
      exact ih 0

end
end K725
