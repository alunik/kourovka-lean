import K2014.ElimTest
import K2014.Normal
import K2014.Peel

namespace K2014
open Elim

/-- A relation on the two parts survives any evaluation respecting their internal
relations, killing the crossing letters and their relators' vertex commutators. -/
theorem eliminate (t : Tests) {F : Type} [Group F] {s : ℕ → F} {u : Edge → F}
    (h : Raw s u) {H : Type} [Group H] (_l : Laws H) (φ : F →* H)
    (hi : ∀ e, ¬ Cross e → φ (rel s u e) = 1)
    (hc : ∀ e, Cross e → φ (u e) = 1)
    (hv : ∀ e i, Cross e → φ (cm (rel s u e) (s i)) = 1)
    (w : F) (hw : w ∈ innerLetters s u)
    (hn : w ∈ Subgroup.normalClosure (Set.range (rel s u))) : φ w = 1 := by
  have h0 : w ∈ Subgroup.closure (term s u '' { _i : Tag | True }) := by
    simpa using (span_rel h hn)
  have h1 : w ∈ Subgroup.closure (term s u '' { i | keepR i }) := by
    refine peel (term s u) (term_comm h) (term_cube h) (fun _ => True) keepR w h0 ?_
    intro i _ hno
    cases i with
    | r e => exact testR t h hw e (Classical.byContradiction hno)
    | v _ _ | a _ _ => exact (hno trivial).elim
  have h2 : w ∈ Subgroup.closure (term s u '' { i | keepB i }) := by
    refine peel (term s u) (term_comm h) (term_cube h) keepR keepB w h1 ?_
    intro i hy hno
    cases i with
    | r _ | v _ _ => exact (hno hy).elim
    | a f e =>
      have he : Cross e := by
        by_contra he
        exact hno (fun _ => he)
      exact testB t h hw f e he
  have h3 : w ∈ Subgroup.closure (term s u '' { i | keepH i }) := by
    refine peel (term s u) (term_comm h) (term_cube h) keepB keepH w h2 ?_
    intro i hy hno
    cases i with
    | r _ | v _ _ => exact (hno hy).elim
    | a e f =>
      have he : Cross e := by
        by_contra he
        exact hno (fun hx => (he hx).elim)
      have hf : ¬ Cross f := fun hf => hno (fun _ => hf)
      exact testH t h hw e f he hf
  have base : ∀ i, keepH i → φ (term s u i) = 1 := by
    intro i hi'
    cases i with
    | r e => exact hi e hi'
    | v e k =>
      by_cases he : Cross e
      · exact hv e k he
      · rw [term, Elim.map_cm, hi e he, Elim.onecm]
    | a e f =>
      by_cases he : Cross e
      · have hf : Cross f := (show Cross e → Cross f from hi') he
        rw [term, Elim.map_cm, hc f hf, Elim.cm1]
      · rw [term, Elim.map_cm, hi e he, Elim.onecm]
  clear hw hn h0 h1 h2
  induction h3 using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi', rfl⟩ := hx
    exact base i hi'
  | one => exact map_one φ
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, one_mul]
  | inv x _ hx => rw [map_inv, hx, inv_one]

end K2014
