import K2180.RecursionLayout

/-!
# Persistence under a coherent enlargement of the line

Only a relation on selected arrows is used. A lift preserving germs on
open domains in particular preserves equality of the global coordinate
arrows below. No preservation of infinite pasting is required. Full
preimages of open chart images follow from semiconjugacy and convexity.
-/

namespace K2180.Recursion
open Set
noncomputable section

structure Enlargement where
  π : ℝ → ℝ
  mono : Monotone π
  onto : Function.Surjective π
  maps : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  proj : ∀ {f g}, maps f g → ∀ x, π (g x) = f (π x)
  comp : ∀ {f f' g g'}, maps f f' → maps g g' → maps (f ∘ g) (f' ∘ g')
  unique : ∀ {f g g'}, maps f g → maps f g' → g = g'

namespace Enlargement

variable {α β : Type*} {L : Enlargement}

theorem agree {f g f' g' : ℝ → ℝ} (a : L.maps f f') (b : L.maps g g')
    (h : ∀ x, f x = g x) (x : ℝ) : f' x = g' x := by
  have e : f = g := funext h
  subst g
  exact congrFun (L.unique a b) x

theorem full {c d : Chart} (h : L.maps c d) (x : ℝ) :
    x ∈ range d ↔ L.π x ∈ range c := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨L.π y,(L.proj h y).symm⟩
  · intro hx
    obtain ⟨y,hy⟩ := hx
    obtain ⟨a,ha⟩ : ∃ a, c a < c y := by
      rcases c.sign with hc | hc
      · obtain ⟨a,ha⟩ := exists_lt y
        exact ⟨a,hc ha⟩
      · obtain ⟨a,ha⟩ := exists_gt y
        exact ⟨a,hc ha⟩
    obtain ⟨b,hb⟩ : ∃ b, c y < c b := by
      rcases c.sign with hc | hc
      · obtain ⟨b,hb⟩ := exists_gt y
        exact ⟨b,hc hb⟩
      · obtain ⟨b,hb⟩ := exists_lt y
        exact ⟨b,hc hb⟩
    obtain ⟨u,rfl⟩ := L.onto a
    obtain ⟨v,rfl⟩ := L.onto b
    rw [← L.proj h,hy] at ha
    rw [← L.proj h,hy] at hb
    exact d.convex.out ⟨u,rfl⟩ ⟨v,rfl⟩
      ⟨le_of_not_gt (fun a => ha.not_ge (L.mono a.le)),
       le_of_not_gt (fun b => hb.not_ge (L.mono b.le))⟩

variable {e e' : α → Chart} {t t' : β → Chart}

theorem sep (he : ∀ i, L.maps (e i) (e' i)) (a : Separated e) :
    Separated e' := by
  intro i j x y eq
  have h := congrArg L.π eq
  rw [L.proj (he i),L.proj (he j)] at h
  exact a h

theorem setup (he : ∀ i, L.maps (e i) (e' i))
    (ht : ∀ j, L.maps (t j) (t' j)) (a : Setup e t) : Setup e' t' where
  calls := sep he a.calls
  terminals := sep ht a.terminals
  apart i j x y eq := by
    have h := congrArg L.π eq
    rw [L.proj (he i),L.proj (ht j)] at h
    exact a.apart i j _ _ h

theorem slots (he : ∀ i, L.maps (e i) (e' i))
    (ht : ∀ j, L.maps (t j) (t' j)) (w : List α) (j : β) :
    L.maps (slot e t (w,j)) (slot e' t' (w,j)) := by
  induction w with
  | nil => exact ht j
  | cons i w ih =>
    have h := L.comp (he i) ih
    exact h

theorem hit (he : ∀ i, L.maps (e i) (e' i)) (x : ℝ) :
    Hit e' x ↔ Hit e (L.π x) :=
  exists_congr fun i => full (he i) x

theorem hit_slots (he : ∀ i, L.maps (e i) (e' i))
    (ht : ∀ j, L.maps (t j) (t' j)) (x : ℝ) :
    Hit (slot e' t') x ↔ Hit (slot e t) (L.π x) :=
  hit (e := slot e t) (e' := slot e' t') (fun a => slots he ht a.1 a.2) x

variable {p p' : β → Line} {q q' : Line}

theorem solution (he : ∀ i, L.maps (e i) (e' i))
    (ht : ∀ j, L.maps (t j) (t' j)) (hp : ∀ j, L.maps (p j) (p' j))
    (hq : L.maps q q') (a : Solution e t p q) : Solution e' t' p' q' where
  call i := agree (L.comp hq (he i)) (L.comp (he i) hq) (a.call i)
  terminal j := agree (L.comp hq (ht j)) (L.comp (ht j) (hp j)) (a.terminal j)

variable {E E' : ℕ × α → Chart} {S S' K K' : Line}

theorem tower (he : ∀ i, L.maps (E i) (E' i))
    (ht : ∀ j, L.maps (t j) (t' j)) (hs : L.maps S S')
    (a : Tower E t S) : Tower E' t' S' where
  toSetup := setup he ht a.toSetup
  step n i := agree (L.comp hs (he (n,i))) (he (n+1,i)) (a.step n i)
  quiet j := agree (L.comp hs (ht j)) (ht j) (a.quiet j)

theorem stored (he : ∀ i, L.maps (E i) (E' i))
    (ht : ∀ j, L.maps (t j) (t' j)) (hp : ∀ j, L.maps (p j) (p' j))
    (hq : L.maps q q') (hs : L.maps S S') (hk : L.maps K K')
    (a : Stored E t S p q K) : Stored E' t' S' p' q' K' where
  toSolution := solution he ht hp hq a.toSolution
  extract := by
    have h : q * S = K * S * q := by rw [← a.extract]; group
    have h' : q' * S' = K' * S' * q' := by
      ext x
      exact agree (L.comp hq hs) (L.comp hk (L.comp hs hq))
        (fun y => DFunLike.congr_fun h y) x
    rw [h']
    group
  first i := agree (L.comp hk (he (0,i))) (L.comp (he (0,i)) hq) (a.first i)
  high n i := agree (L.comp hk (he (n+1,i))) (he (n+1,i)) (a.high n i)
  quiet j := agree (L.comp hk (ht j)) (ht j) (a.quiet j)

end Enlargement

end
end K2180.Recursion
