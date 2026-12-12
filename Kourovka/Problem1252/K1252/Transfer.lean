import K1252.Power
import K1252.FiberRegular
import K1252.FiberSpanning

/-! Transfer of arbitrary bounded tests to the stabilizer of the target. -/
set_option autoImplicit false
noncomputable section
namespace K1252
open Fiber
variable {ι κ D B C : Type} [LinearOrder D] [LinearOrder B] [LinearOrder C]
  {X : ι → Perm D} {Y : κ → Perm D} {p : D}

theorem reachable_of_term (T : κ → Term ι) (X : ι → Perm D) (p : D) (v : D) :
    v ∈ Set.range (walk (run T X) p) → v ∈ Set.range (walk X p) := by
  rintro ⟨w,rfl⟩
  let P := fun v => v ∈ Set.range (walk X p)
  have e (v : D) (i : κ) : P v ↔ P (act v (run T X i)) := by
    obtain ⟨a,_,ha,_⟩ := (T i).form.choose_same X v X v (by intros; rfl)
    rw [Term.eval_form] at ha
    change P v ↔ P (act v ((T i).eval X))
    rw [ha]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u*a, walk_mul _ _ _ _⟩
    · rintro ⟨u, hu⟩
      exact ⟨u*a⁻¹, by rw [walk_mul, hu, walk_cancel]⟩
  exact (closure_walk P e w p).mp ⟨1, walk_one _ _⟩

theorem project_reverse {T : κ → Term ι} {S : ι → Term κ} [Nonempty B]
    (a : D × κ → Perm B)
    (he : run T (run S (block Y a)) = block Y a) :
    run T (run S Y) = Y := by
  rw [run_block, run_block] at he
  obtain ⟨b⟩ := ‹Nonempty B›
  funext i
  apply perm_ext
  intro v
  exact congrArg (fun g : Perm (D ×ₗ B) => (ofLex (act (toLex (v,b)) g)).1) (congrFun he i)

namespace Fiber.Tree
variable (U : Tree Y p)

def Shortens (L M : ℕ) : Prop :=
  1 ≤ M ∧ ∀ v w, walk Y v w = v → wlen w ≤ L →
    wlen (U.read v w) ≤ M ∨ ∃ i : U.Basis, ∃ k : ℤ, U.read v w = FreeGroup.of i ^ k

theorem label_read (A : U.Basis → Perm B) (v : D) (w : FreeGroup κ) :
    along Y (U.extend A) v w = FreeGroup.lift A (U.read v w) := by
  refine wordInd (fun u => ∀ z, along Y (U.extend A) z u =
    FreeGroup.lift A (U.read z u)) ?_ ?_ ?_ ?_ w v
  · simp [read]
  · intro i z
    simp only [read, along_of]
    by_cases ht : U.OnTree (z,i)
    · rw [U.extend_on _ ht, U.extend_on _ ht, map_one]
    · have ht' (a : U.Basis → Perm B) : U.extend a (z,i) = a ⟨(z,i),ht⟩ :=
        U.extend_off _ ⟨(z,i),ht⟩
      rw [ht', show U.extend FreeGroup.of (z,i) = FreeGroup.of ⟨(z,i),ht⟩ from
        U.extend_off _ ⟨(z,i),ht⟩, FreeGroup.lift_apply_of]
  · intro a b ha hb z
    rw [along_mul, ha, hb, read, read, read, along_mul, map_mul]
  · intro a ha z
    rw [along_inv, ha, read, read, along_inv, map_inv]

def descend (P : PointTest κ) : PointTest U.Basis :=
  fun A x => ∀ v, P (block Y (U.extend A)) (toLex (v,x))

theorem descend_local {L M : ℕ} {P : PointTest κ}
    (hl : LocalAt L P) (hs : U.Shortens L M) : LocalAt M (U.descend P) := by
  intro B C _ _ A x A' x' he
  refine forall_congr' fun v => hl _ _ _ _ ?_
  intro w hw
  rw [walk_block, walk_block, pair_le, pair_le, U.label_read, U.label_read]
  refine or_congr Iff.rfl (and_congr_right fun hv => ?_)
  change walk A x (U.read v w) ≤ x ↔ walk A' x' (U.read v w) ≤ x'
  rcases hs.2 v w hv hw with hm | ⟨i,k,e⟩
  · exact he _ hm
  · rw [e]
    exact he.zpow _ (by rw [wlen_of]; exact hs.1) k

theorem descend_all {P : PointTest κ} (A : U.Basis → Perm B) :
    (∀ x, U.descend P A x) ↔ ∀ z, P (block Y (U.extend A)) z := by
  constructor
  · intro h z
    obtain ⟨⟨v,x⟩,rfl⟩ := toLex.surjective z
    exact h x v
  · exact fun h x v => h (toLex (v,x))

theorem descend_tests (R : Tree X p) {T : κ → Term ι} {S : ι → Term κ}
    {P : PointTest κ} (h : Split T S) (hY : run T X = Y) (ht : Tests T S P) :
    Tests (R.induced U T) (U.induced R S) (U.descend P) := by
  intro B _ A
  cases isEmpty_or_nonempty B with
  | inl hempty =>
    exact ⟨fun _ x => isEmptyElim x, fun _ => funext fun i =>
      perm_ext fun x => isEmptyElim x⟩
  | inr _ =>
    rw [U.descend_all, ← ht, R.reverse_extend_iff U h hY]

end Fiber.Tree
end K1252
