import K725.Question
import SmallPresentation.Words

namespace K725
open SmallPresentationStatements

theorem transport {A H : Type} [Group A] [Group H] (f : A →* H)
    {B : List (Raw 4)} {v : Fin 3 → A} {x : A} (hx : Built B v x) :
    Built B (fun i => f (v i)) (f x) := by
  induction hx with
  | var i => exact .var i
  | op b hb a ha ih =>
    rw [show f (value a b) = value (fun i => f (a i)) b from Word.map_eval f a b]
    exact .op b hb _ ih

theorem universal {B : List (Raw 4)} {w : Raw 3}
    (h : Built B FreeGroup.of (FreeGroup.mk w)) : Expressible B w := by
  intro G inst
  let F : FreeGroup (Fin 3) →* ((Fin 3 → G) → G) :=
    { toFun := fun x a => FreeGroup.lift a x
      map_one' := by funext a; exact map_one _
      map_mul' := by intro x y; funext a; exact map_mul _ _ _ }
  have hv : (fun i => F (FreeGroup.of i)) = (fun i (a : Fin 3 → G) => a i) := by
    funext i a
    exact FreeGroup.lift_apply_of
  have ht := transport F h
  rw [hv] at ht
  exact ht

theorem specialize {B : List (Raw 4)} {w : Raw 3} (h : Expressible B w)
    {G : Type} [Group G] (a : Fin 3 → G) : Built B a (value a w) := by
  let ev : ((Fin 3 → G) → G) →* G :=
    { toFun := fun u => u a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact transport ev (h G)
end K725
