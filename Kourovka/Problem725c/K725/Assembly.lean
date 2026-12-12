import K725.Reduction
import K725.Inner
import K725.Outer
import Mathlib.Data.Fin.VecNotation

namespace K725
open SmallPresentationStatements

theorem realize {n m : ℕ} (P : FP n m) :
    Nonempty (Witness P (Equiv.Perm (ℤ × ℤ × P.Group))) := by
  obtain ⟨p,q,d,j,hj,hp,hq,hd,hr⟩ := inner_exists P.Group
  let g (i : ℕ) : P.Group := if h : i < n then PresentedGroup.of ⟨i,h⟩ else 1
  obtain ⟨x,y,z,e,he,hs,hc,hb,hk⟩ :=
    outer_exists p q (fun i => d (g i)) hp hq (fun i => hd (g i))
  let v : Fin 3 → Equiv.Perm (ℤ × ℤ × P.Group) := ![x,y,z]
  refine ⟨⟨v, {x,y,z}, ?_, hs, e.comp j, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> simp [v]
  · intro i
    change code x y z i.val = e (j (PresentedGroup.of i))
    rw [hc, hr]
    simp only [g, dite_eq_left i.isLt]
  · intro b hm hn i
    apply hb _ (hm 0) _ (hm 1) _ (hm 2) _ i.val
    by_contra! hh
    apply hn
    funext k
    fin_cases k
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  · intro u hu
    apply hj
    rw [map_one]
    exact hk (j u) hu

theorem reduction {n m : ℕ} (P : FP n m) (w : Raw n) :
    Expressible (ops (relations P)) (target w) ↔ P.wordProblem w :=
  ⟨backward (Classical.choice (realize P)) w, forward P w⟩
end K725
