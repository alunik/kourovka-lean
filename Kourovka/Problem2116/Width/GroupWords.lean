import Width.Factor
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! An arbitrary symmetric word metric is bounded on the stabilizer.
There must be generators reaching outside each ball around the origin. -/
noncomputable section
namespace Width
open Classical

private def signed (S : Set G) := {a : G | a ∈ S ∨ a⁻¹ ∈ S}

private theorem reverse_word (S : Set G) (g : G) (n : ℕ) (hw : Word (signed S) g n) :
    Word (signed S) g⁻¹ n := by
  obtain ⟨w, hw, rfl, hn⟩ := hw
  refine ⟨(w.map fun a => a⁻¹).reverse, ?_, (List.prod_inv_reverse _).symm, by simpa⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  rcases hw b hb with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

private theorem concat_word (S : Set G) {g h : G} {m n : ℕ} (hg : Word S g m)
    (hh : Word S h n) : Word S (g*h) (m+n) := by
  obtain ⟨v,hv,rfl,hvm⟩ := hg
  obtain ⟨w,hw,rfl,hwn⟩ := hh
  refine ⟨v ++ w, ?_, List.prod_append, ?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hv a) (hw a)
  · rw [List.length_append]
    exact Nat.add_le_add hvm hwn

private theorem reach (S : Set G) (gen : ∀ g, ∃ n, Word (signed S) g n) (r : ℕ) :
    ∃ p ∈ signed S, ¬ Low r (p.val o) := by
  by_contra! h
  have closed (w : List G) (hw : ∀ a ∈ w, a ∈ signed S) : Low r (w.prod.val o) := by
    induction w with
    | nil => exact fun _ _ => rfl
    | cons a w ih =>
      exact (low_iff a r (h a (hw a List.mem_cons_self)) _).mpr
        (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))
  obtain ⟨u, hu⟩ := exists_ne (1 : H)
  obtain ⟨_, w, hw, e, _⟩ := gen (move (r+1) u)
  have low := closed w hw
  rw [e] at low
  have he := low (r+1) (Nat.lt_succ_self _)
  rw [move_at] at he
  exact hu ((mul_one u).symm.trans he)

theorem symmetric_width
    (bound : ∀ l : G → ℕ, IsLen l → ∃ L, ∀ b ∈ B, l b ≤ L)
    (S : Set G)
    (gen : ∀ g : G, ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g) :
    ∃ n : ℕ, ∀ g : G, ∃ w : List G,
      (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g ∧ w.length ≤ n := by
  have hgen (g : G) : ∃ n, Word (signed S) g n := by
    obtain ⟨w, hw, e⟩ := gen g
    exact ⟨w.length, w, hw, e, le_rfl⟩
  let l (g : G) := Nat.find (hgen g)
  have spec (g : G) : Word (signed S) g (l g) := Nat.find_spec (hgen g)
  have minimal (g : G) {n : ℕ} (h : Word (signed S) g n) : l g ≤ n :=
    Nat.find_min' (hgen g) h
  have inv_le (g : G) : l g⁻¹ ≤ l g := minimal _ (reverse_word S g _ (spec g))
  have hl : IsLen l :=
    ⟨fun g => Nat.le_antisymm (inv_le g) (by simpa only [inv_inv] using inv_le g⁻¹),
     fun a b => minimal _ (concat_word _ (spec a) (spec b))⟩
  obtain ⟨L, hL⟩ := bound l hl
  refine ⟨2 + 2 * L, fun g => ?_⟩
  obtain ⟨r, hr⟩ := (g.val o).2
  obtain ⟨p, hp, hout⟩ := reach S hgen r
  have hshort : l p ≤ 1 :=
    minimal p ⟨[p], by simpa using hp, by simp, le_rfl⟩
  obtain ⟨b, hb, c, hc, e⟩ := factor p g r hr hout
  have hg : l g ≤ 2 + 2 * L := by
    rw [e]
    have h1 := hl.mul (p⁻¹ * b * p) c
    have h2 := hl.mul (p⁻¹ * b) p
    have h3 := hl.mul p⁻¹ b
    have h4 := inv_le p
    have h5 := hL b hb
    have h6 := hL c hc
    omega
  obtain ⟨w, hw, he, hn⟩ := spec g
  exact ⟨w, hw, he, hn.trans hg⟩

end Width
