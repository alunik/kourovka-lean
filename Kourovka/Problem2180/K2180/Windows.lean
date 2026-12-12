import K2180.Arena
import K2180.Sparsify
import K2180.TransportSigned

/-! Finite classes of separated windows and uniformity of local words. -/
namespace K2180.Windows
open Local Arena Set
open K2179.Localized (Site chart Separated Placed Supported region chart_injective)
open K2179.Recurrence K2179.Selectors K2179.LocalRules
open K2179.Baseline (RuleAt)
noncomputable section
variable {A : Base.Alphabet} {p q : Site} {r : ℕ} {f : Line} {M : ℝ}

def coord (p : Site) (x : ℝ) := if p.2 then x - p.1 else p.1 - x

@[simp] theorem in_out (p : Site) (x : ℝ) : chart p (coord p x) = x := by
  rcases p with ⟨j,_|_⟩ <;> simp [chart,coord]

@[simp] theorem out_in (p : Site) (x : ℝ) : coord p (chart p x) = x := by
  rcases p with ⟨j,_|_⟩ <;> simp [chart,coord]

theorem copy (h : RuleAt ternary f M r) (e : label r p = label r q)
    (t : ℝ) (ht : |t| ≤ M) :
    coord p (f (chart p t)) = coord q (f (chart q t)) := by
  rcases p with ⟨i,_|_⟩
  all_goals rcases q with ⟨j,_|_⟩
  all_goals
    have h₀ : ∀ x : ℝ, |x - (i:ℝ)| ≤ M →
        (Straight ternary r (2*i) (2*j) → f (x + ((j:ℝ) - i)) = f x + ((j:ℝ) - i)) ∧
        (Reversed ternary r (2*i) (2*j) → f ((j:ℝ) + i - x) = (j:ℝ) + i - f x) := by
      intro x hx
      have hh := h (2*i) (2*j) x
      push_cast at hh
      rw [show 2*(i:ℝ)/2=i by ring, show (2*(j:ℝ)-2*i)/2=(j:ℝ)-i by ring,
        show (2*(j:ℝ)+2*i)/2=(j:ℝ)+i by ring] at hh
      exact hh hx
    simp only [coord,chart,Bool.false_eq_true,ite_false,ite_true]
  · have he : Straight ternary r (2*i) (2*j) := by
      refine ⟨(word_eq.mp e).1,?_⟩
      intro z hz
      simpa [sign,doubled] using (word_eq.mp e).2 (-z) (by omega)
    have a := (h₀ (i + -t) (by simpa using ht)).1 he
    rw [show (i:ℝ) + -t + (j - i) = j + -t by ring] at a
    linarith
  · have he : Reversed ternary r (2*j) (2*i) := reversed_iff_backWord.mpr e.symm
    have hk : Reversed ternary r (2*i) (2*j) := by
      refine ⟨he.1.symm,?_⟩
      intro z hz
      have a := he.2 (-z) (by omega)
      simpa [sub_eq_add_neg] using (congrArg Bool.not a).symm
    have a := (h₀ (i + -t) (by simpa using ht)).2 hk
    rw [show (j:ℝ)+i-(i + -t) = j + t by ring] at a
    linarith
  · have he : Reversed ternary r (2*i) (2*j) := reversed_iff_backWord.mpr e
    have a := (h₀ (i + t) (by simpa using ht)).2 he
    rw [show (j:ℝ)+i-(i+t) = j + -t by ring] at a
    linarith
  · have he : Straight ternary r (2*i) (2*j) := straight_iff_frontWord.mpr e
    have a := (h₀ (i + t) (by simpa using ht)).1 he
    rw [show (i:ℝ)+t+(j-i) = j + t by ring] at a
    linarith

theorem wide_separated {T : Set Site} {D : ℤ} (h : Wide T D) (u : 2*M ≤ (D:ℝ)) :
    Separated T (Ioo (-M) M) := by
  intro p hp q hq x hx y hy e
  by_contra ne
  rcases h _ hp _ hq ne with h|h
  · have k : (p.1:ℝ) + D < q.1 := by exact_mod_cast h
    unfold chart at e
    split_ifs at e <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · have k : (q.1:ℝ) + D < p.1 := by exact_mod_cast h
    unfold chart at e
    split_ifs at e <;> linarith [hx.1,hx.2,hy.1,hy.2]

structure Partition (V : Sites) (D : ℤ) where
  ι : Type
  finite : Finite ι
  cells : ι → Sites
  sub : ∀ i, (cells i).T ⊆ V.T
  tag : V.T → ι
  belongs : ∀ p, p.val ∈ (cells (tag p)).T
  unique : ∀ p : V.T, ∀ i, p.val ∈ (cells i).T → tag p = i
  spaced : ∀ i, Wide (cells i).T D

theorem split_sites (V : Sites) (D : ℤ) (r₀ : ℕ) :
    ∃ P : Partition V D, ∀ i, ∀ p ∈ (P.cells i).T, ∀ q ∈ (P.cells i).T,
      label r₀ p = label r₀ q := by
  obtain ⟨r,hr,h⟩ := far_atom D r₀
  let T := range (fun p : V.T => label r p)
  let C (i : T) := {p : Site | p ∈ V.T ∧ label r p = i.val}
  have sub (i : T) : C i ⊆ V.T := fun _ hp => hp.1
  have rule (i : T) : WindowRule ternary (max V.radius r) (C i) := by
    intro a b e
    change (_ ∧ label r a = i.val) ↔ (_ ∧ label r b = i.val)
    rw [V.rule a b (word_shrink e (le_max_left _ _)),
      show label r a = label r b from word_shrink e (le_max_right _ _)]
  have ne (i : T) : (C i).Nonempty := by
    obtain ⟨p,hp⟩ := i.property
    exact ⟨p,p.property,hp⟩
  let cells (i : T) : Sites := ⟨C i,ne i,_,rule i,V.sep.mono (sub i)⟩
  let tag (p : V.T) : T := ⟨_,p,rfl⟩
  have hw (i : T) : Wide (cells i).T D := by
    intro p hp q hq e
    exact h p _ rfl _ (Eq.trans hq.2 (Eq.symm hp.2)) e
  refine ⟨⟨T,inferInstance,cells,sub,tag,fun p => ⟨p.property,rfl⟩,
    fun _ _ he => Subtype.ext he.2,hw⟩,?_⟩
  intro i p hp q hq
  exact word_shrink (Eq.trans hp.2 (Eq.symm hq.2)) hr

def staticIndex (A : Base.Alphabet) (i : Window A.r × Bool) := A.index (some i)

theorem static_ne (A : Base.Alphabet) (i : Window A.r × Bool) :
    staticIndex A i ≠ Base.extra A := fun h => by cases A.index.injective h

theorem static (m : Model A) : Transport.Static A.B (staticIndex A) m.s m.π := by
  obtain ⟨p,hp⟩ := m.static
  have h₁ : Base.tuple A 1 ∘ staticIndex A = A.B := funext (Base.static A 1)
  have h₂ : source A m.s ∘ staticIndex A = m.s ∘ staticIndex A := by
    funext i
    exact Function.update_of_ne (static_ne A i) _ _
  have h := Transport.lift_static p (staticIndex A)
  rw [h₁,h₂,hp] at h
  exact h

theorem law (m : Model A) (v : FreeGroup (Window A.r × Bool)) :
    Local.Law (FreeGroup.lift (m.s ∘ staticIndex A) v) := by
  have h := Local.eval_rule m.rules (FreeGroup.map (staticIndex A) v).toWord
  rw [eval,FreeGroup.mk_toWord,← MonoidHom.comp_apply,Transport.lift_map] at h
  exact h

#print axioms split_sites
#print axioms copy
end
end K2180.Windows
