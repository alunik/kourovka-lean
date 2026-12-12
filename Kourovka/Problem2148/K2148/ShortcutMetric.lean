import K2148.Walk

/-! The graph metric obtained by making each left coset a clique. -/
namespace K2148.Cay

variable {G : Type} [Group G]

namespace ShortcutConstruction

open QuotientGroup
variable (X : Cay G) (H : Subgroup G)

/-- Allow every original step and every step inside one coset. -/
def Link (a b : G) : Prop :=
  X.d a b ≤ 1 ∨ (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b

inductive Chain : G → G → ℕ → Prop where
  | refl (a : G) : Chain a a 0
  | cons {a b c : G} {n : ℕ} (h : Link X H a b) (t : Chain b c n) :
      Chain a c (n+1)

variable {X H} {a b c : G} {n m : ℕ}

theorem Link.flip (h : Link X H a b) : Link X H b a := by
  rcases h with h | h
  · exact Or.inl (by rw [X.symm]; exact h)
  · exact Or.inr h.symm

theorem Link.translate (h : Link X H a b) (g : G) : Link X H (g*a) (g*b) := by
  rcases h with h | h
  · exact Or.inl (by rw [X.left]; exact h)
  · exact Or.inr (congrArg (fun x : G ⧸ H => g • x) h)

theorem Chain.append (p : Chain X H a b n) (q : Chain X H b c m) :
    Chain X H a c (n+m) := by
  induction p with
  | refl => simpa using q
  | cons h _ ih =>
    rw [Nat.succ_add]
    exact .cons h (ih q)

theorem Chain.reverse (p : Chain X H a b n) : Chain X H b a n := by
  induction p with
  | refl => exact .refl _
  | cons h _ ih => exact ih.append (.cons h.flip (.refl _))

theorem Chain.translate (p : Chain X H a b n) (g : G) : Chain X H (g*a) (g*b) n := by
  induction p with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (h.translate g) ih

theorem Chain.cut (p : Chain X H a b n) (i : ℕ) (hi : i ≤ n) :
    ∃ c : G, Chain X H a c i ∧ Chain X H c b (n-i) := by
  induction p generalizing i with
  | refl =>
    obtain rfl : i = 0 := by omega
    exact ⟨_, .refl _, .refl _⟩
  | cons h p ih =>
    cases i with
    | zero => exact ⟨_, .refl _, .cons h p⟩
    | succ i =>
      obtain ⟨c, hp, hq⟩ := ih i (by omega)
      exact ⟨c, .cons h hp, by simpa only [Nat.succ_sub_succ_eq_sub] using hq⟩

variable (X H)

noncomputable def length (a b : G) : ℕ := sInf {n | Chain X H a b n}

theorem shortest (a b : G) : Chain X H a b (length X H a b) := by
  obtain ⟨p, hp, hp0, hpb⟩ := X.geodesic a b
  have go : ∀ j ≤ X.d a b, Chain X H (p 0) (p j) j := by
    intro j
    induction j with
    | zero => exact fun _ => .refl _
    | succ j ih =>
      intro hj
      exact (ih (by omega)).append (.cons (Or.inl (hp.1 j hj)) (.refl _))
  have h := go _ le_rfl
  rw [hp0, hpb] at h
  exact Nat.sInf_mem (s := {n | Chain X H a b n}) ⟨_, h⟩

theorem bound {n : ℕ} (p : Chain X H a b n) : length X H a b ≤ n :=
  Nat.sInf_le (s := {n | Chain X H a b n}) p

theorem length_tri (a b c : G) : length X H a c ≤ length X H a b + length X H b c :=
  bound X H ((shortest X H a b).append (shortest X H b c))

theorem length_sep {a b : G} (h : length X H a b = 0) : a = b := by
  have p := shortest X H a b
  rw [h] at p
  cases p
  rfl

noncomputable def metric : Cay G where
  d := length X H
  self a := Nat.eq_zero_of_le_zero (bound X H (.refl a))
  sep := length_sep X H
  symm a b := le_antisymm (bound X H (shortest X H b a).reverse)
    (bound X H (shortest X H a b).reverse)
  tri := length_tri X H
  left g a b := by
    apply le_antisymm (bound X H ((shortest X H a b).translate g))
    have p := (shortest X H (g*a) (g*b)).translate g⁻¹
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at p
    exact bound X H p
  split a b i hi := by
    obtain ⟨c, hp, hq⟩ := (shortest X H a b).cut i hi
    have := bound X H hp
    have := bound X H hq
    have := length_tri X H a c b
    exact ⟨c, by omega, by omega⟩

end ShortcutConstruction

open ShortcutConstruction in
/-- Existence of the metric in which all cosets are cliques. -/
theorem shortcuts (X : Cay G) (H : Subgroup G) : ∃ Y, X.Shortcuts Y H := by
  refine ⟨metric X H, fun a b => ?_⟩
  change length X H a b ≤ 1 ↔ Link X H a b
  refine ⟨fun h => ?_, fun h => bound X H (.cons h (.refl _))⟩
  have p := shortest X H a b
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · have he := length_sep X H h
    subst b
    exact Or.inr rfl
  · rw [h] at p
    cases p with
    | cons h p => cases p; exact h

end K2148.Cay
