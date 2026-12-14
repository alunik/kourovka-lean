import K516.RE
import K516.Basic

/-! Computable sequences of words and substitution into an effective group. -/

noncomputable section
namespace K516

/-- The alphabet consists of a fixed finite tuple of group elements.
    The Boolean sign is true for a generator and false for its inverse. -/
def WordSequence {G : Type} [Group G] (w : ℕ → G) : Prop :=
  ∃ (k : ℕ) (v : Fin k → G) (c : ℕ → List (Fin k × Bool)), Computable c ∧
    ∀ n, w n = ((c n).map fun t => if t.2 then v t.1 else (v t.1)⁻¹).prod

namespace WordSequence

variable {G H : Type} [Group G] [Group H]

theorem const (g : G) : WordSequence fun _ => g := by
  exact ⟨1, fun _ => g, fun _ => [(0, true)], Computable.const _, fun _ => by simp⟩

theorem map {w : ℕ → G} (hw : WordSequence w) (f : G →* H) :
    WordSequence fun n => f (w n) := by
  obtain ⟨k, v, c, hc, he⟩ := hw
  refine ⟨k, f ∘ v, c, hc, fun n => ?_⟩
  change f (w n) = _
  rw [he n, map_list_prod, List.map_map]
  simp [Function.comp_def, apply_ite f]

private theorem rename {k l : ℕ} (e : Fin k → Fin l) :
    Primrec fun ts : List (Fin k × Bool) => ts.map fun t => (e t.1, t.2) :=
  Primrec.list_map (g := fun (_ : List (Fin k × Bool)) (t : Fin k × Bool) => (e t.1, t.2)) Primrec.id
    ((Primrec.dom_finite fun t : Fin k × Bool => (e t.1, t.2)).comp Primrec.snd)

/-- Concatenate the two words after renaming into a common alphabet. -/
theorem mul {v w : ℕ → G} (hv : WordSequence v) (hw : WordSequence w) :
    WordSequence fun n => v n * w n := by
  obtain ⟨k, a, c, hc, he⟩ := hv
  obtain ⟨l, b, d, hd, hf⟩ := hw
  refine ⟨k + l, Fin.append a b, _, Computable.list_append.comp
    ((rename (Fin.castAdd l)).to_comp.comp hc)
    ((rename (Fin.natAdd k)).to_comp.comp hd), fun n => ?_⟩
  simp only [he n, hf n, List.map_append, List.prod_append, List.map_map, Function.comp_def,
    Fin.append_left, Fin.append_right]

private def evalCodes {k : ℕ} (E : Effective H) (z : ℕ) (v : List.Vector ℕ k)
    (ts : List (Fin k × Bool)) : ℕ :=
  ts.foldr (fun t r => E.mul (if t.2 then v.get t.1 else E.inv (v.get t.1)) r) z

private theorem evalCodes_p {k : ℕ} (E : Effective H) (z : ℕ) :
    Primrec₂ (evalCodes (k := k) E z) := by
  let step (a : List.Vector ℕ k × List (Fin k × Bool)) (t : (Fin k × Bool) × ℕ) :=
    E.mul (if t.1.2 then a.1.get t.1.1 else E.inv (a.1.get t.1.1)) t.2
  have step_p : Primrec₂ step := by
    have get_p : Primrec fun x : (List.Vector ℕ k × List (Fin k × Bool)) ×
        ((Fin k × Bool) × ℕ) => x.1.1.get x.2.1.1 :=
      Primrec.vector_get.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    exact E.mul_p.comp (Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
      get_p (E.inv_p.comp get_p)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const z) step_p

/-- One computable substitution works for every valid parameter. No decision
    procedure for validity, and no algorithm for selecting homomorphisms, is used. -/
theorem realize {w : ℕ → G} (hw : WordSequence w) (E : Effective H)
    {α : Type} [Primcodable α] {p : α → Prop} (φ : ∀ a, p a → G →* H)
    (hφ : ∀ g, ∃ f : α → ℕ, Computable f ∧ ∀ a ha, E.decode (f a) = φ a ha g)
    (n : α → ℕ) (hn : Computable n) :
    ∃ f : α → ℕ, Computable f ∧ ∀ a ha, E.decode (f a) = φ a ha (w (n a)) := by
  obtain ⟨k, v, c, hc, he⟩ := hw
  obtain ⟨z, hz⟩ := E.onto 1
  choose code hcode hdecode using fun i => hφ (v i)
  refine ⟨_, (evalCodes_p (k := k) E z).to_comp.comp
    (Computable.vector_ofFn hcode) (hc.comp hn), fun a ha => ?_⟩
  rw [he (n a)]
  generalize c (n a) = ts
  induction ts with
  | nil => simpa [evalCodes] using hz
  | cons t ts ih =>
    simp only [evalCodes, List.foldr_cons, E.decode_mul, List.map_cons, List.prod_cons,
      map_mul] at ih ⊢
    rw [ih]
    rcases t with ⟨i,b⟩
    cases b <;> simp [E.decode_inv, hdecode i a ha]

end WordSequence
end K516
