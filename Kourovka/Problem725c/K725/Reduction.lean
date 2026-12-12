import K725.Operations
import SmallPresentation.Computability

/-! The computable reduction for an arbitrary finite presentation. -/
namespace K725
open SmallPresentationStatements
noncomputable section

variable {n m : ℕ}
def letter (i : Fin n) : F := code X (FreeGroup.of 1) (FreeGroup.of 2) i.val
def sigma (n : ℕ) : FreeGroup (Fin n) →* F := FreeGroup.lift letter
def relations (P : FP n m) : List F :=
  X^2 :: List.ofFn (fun i => sigma n (FreeGroup.mk (P.relator i)))

def target (w : Raw n) : Raw 3 :=
  Word.subst (fun i => rep (letter i)) w ++ Word.gen 0

theorem computable_target (n : ℕ) : Computable (@target n) :=
  (Primrec.list_append.comp (Word.subst_primrec (fun i : Fin n => rep (letter i)))
      (Primrec.const (Word.gen (0 : Fin 3)))).to_comp

theorem mk_target (w : Raw n) : FreeGroup.mk (target w) = sigma n (FreeGroup.mk w) * X := by
  have hid : FreeGroup.lift (FreeGroup.of : Fin 3 → F) = MonoidHom.id F := by
    ext i
    simp
  have ev (v : Raw 3) : Word.eval FreeGroup.of v = FreeGroup.mk v := by
    simp only [Word.eval, hid, MonoidHom.id_apply]
  rw [← ev, target, Word.eval_append, Word.eval_gen, Word.eval_subst]
  simp only [ev, mk_rep]
  rfl

theorem forward (P : FP n m) (w : Raw n) (h : P.wordProblem w) :
    Expressible (ops (relations P)) (target w) := by
  apply universal
  rw [mk_target]
  apply positive _ (by simp [relations])
  have hw : FreeGroup.mk w ∈ Subgroup.normalClosure P.relSet :=
    (QuotientGroup.eq_one_iff (FreeGroup.mk w)).mp h
  let H := Subgroup.normalClosure {r | r ∈ relations P}
  have hh : Subgroup.normalClosure P.relSet ≤ H.comap (sigma n) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    change sigma n (FreeGroup.mk (P.relator i)) ∈ H
    apply Subgroup.subset_normalClosure
    exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact hh hw

variable {A : Type} [Group A]

theorem lift_sigma (a : Fin 3 → A) (w : FreeGroup (Fin n)) :
    FreeGroup.lift a (sigma n w) =
      FreeGroup.lift (fun i : Fin n => code (a 0) (a 1) (a 2) i.val) w := by
  suffices h : (FreeGroup.lift a).comp (sigma n) =
      FreeGroup.lift (fun i : Fin n => code (a 0) (a 1) (a 2) i.val) from
    DFunLike.congr_fun h w
  ext i
  simp only [MonoidHom.comp_apply, sigma, FreeGroup.lift_apply_of, letter, X,
    code, moved, bracket, map_mul, map_inv, map_pow]

/-- Data needed to refute expressibility. -/
structure Witness (P : FP n m) (A : Type) [Group A] where
  a : Fin 3 → A
  S : Set A
  mem : ∀ i, a i ∈ S
  sq : ∀ b ∈ S, b * b = 1
  j : P.Group →* A
  yes : ∀ i : Fin n, code (a 0) (a 1) (a 2) i.val = j (PresentedGroup.of i)
  no : ∀ b : Fin 3 → A, (∀ i, b i ∈ S) → b ≠ a →
       ∀ i : Fin n, code (b 0) (b 1) (b 2) i.val = 1
  detect : ∀ g, j g * a 0 ∈ S → g = 1

variable {P : FP n m}

theorem read_code (W : Witness P A) (w : FreeGroup (Fin n)) :
    FreeGroup.lift W.a (sigma n w) = W.j (PresentedGroup.mk P.relSet w) := by
  rw [lift_sigma]
  have h : FreeGroup.lift (fun i : Fin n => code (W.a 0) (W.a 1) (W.a 2) i.val) =
      W.j.comp (PresentedGroup.mk P.relSet) := by
    ext i
    rw [FreeGroup.lift_apply_of]
    exact W.yes i
  exact DFunLike.congr_fun h w

theorem vanishing (W : Witness P A) :
    ∀ r ∈ relations P, ∀ b : Fin 3 → A, (∀ i, b i ∈ W.S) → FreeGroup.lift b r = 1 := by
  intro r hr b hb
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [X, map_pow, FreeGroup.lift_apply_of, pow_two]
    exact W.sq _ (hb 0)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  by_cases he : b = W.a
  · subst b
    rw [read_code, PresentedGroup.one_of_mem (show FreeGroup.mk (P.relator i) ∈ P.relSet
      from ⟨i,rfl⟩), map_one]
  · rw [lift_sigma]
    have h : FreeGroup.lift (fun i : Fin n => code (b 0) (b 1) (b 2) i.val) =
        (1 : FreeGroup (Fin n) →* A) := by
      ext j
      rw [FreeGroup.lift_apply_of]
      exact W.no b hb he j
    rw [h]
    rfl

theorem backward (W : Witness P A) (w : Raw n)
    (h : Expressible (ops (relations P)) (target w)) : P.wordProblem w := by
  have hmem := invariant W.S (vanishing W) W.mem (specialize h W.a)
  rw [value, mk_target, map_mul, read_code, X, FreeGroup.lift_apply_of] at hmem
  exact W.detect _ hmem

end
end K725
