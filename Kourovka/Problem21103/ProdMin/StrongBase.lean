import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Data.Set.Finite.Lattice

/-!
Preparatory facts for the strong coloring. We use the initial well-orders on two
successive cardinals. A point is called high if its cofinality is at least the
predecessor cardinal. We only need stationarity against closure under one function.
-/
noncomputable section
namespace ProdMin.Strong
open Cardinal Order Set
set_option linter.unusedSectionVars false

variable {A K J : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
  [Nonempty A] [NoMaxOrder A]

lemma bound {s : Set A} (h : #s < #A) : ∃ a, ∀ x ∈ s, x < a := by
  apply not_isCofinal_iff.mp
  intro hc
  exact h.not_ge (by simpa using cof_le hc)

lemma boundFn {J : Type} (h : #J < #A) (f : J → A) : ∃ a, ∀ i, f i < a := by
  obtain ⟨a, ha⟩ := bound (s := range f) (mk_range_le.trans_lt h)
  exact ⟨a, fun i => ha _ ⟨i, rfl⟩⟩

lemma often {J : Type} (h : #J < #A) (f : A → J) :
    ∃ i, ∀ a, ∃ b, a < b ∧ f b = i := by
  by_contra!
  choose g hg using this
  obtain ⟨b, hb⟩ := boundFn h g
  exact hg (f b) b (hb _) rfl

def High (K : Type) (d : A) : Prop :=
  ∀ s : Set A, #s < #K → (∀ x ∈ s, x < d) → ∃ y < d, ∀ x ∈ s, x < y

lemma High.fn {d : A} (hd : High K d) (h : #J < #K) (f : J → A) (hf : ∀ j, f j < d) :
    ∃ a < d, ∀ j, f j < a := by
  obtain ⟨a, ha, h'⟩ := hd (range f) (mk_range_le.trans_lt h) (by simpa)
  exact ⟨a, ha, fun i => h' _ ⟨i, rfl⟩⟩

lemma High.some {d : A} (hd : High K d) [Infinite K] : ∃ x, x < d := by
  obtain ⟨x,hx,_⟩ := hd ∅ (by simpa using (aleph0_pos.trans_le (aleph0_le_mk K))) (by simp)
  exact ⟨x,hx⟩

def Rich (K : Type) (s : Set A) : Prop :=
  ∀ f : A → A, ∃ d ∈ s, High K d ∧ ∀ x < d, f x < d

lemma tailClub (a : A) : IsClub (Ioi a) where
  dirSupClosed t ht ht₀ _ b hb := by
    obtain ⟨x,hx⟩ := ht₀
    exact lt_of_lt_of_le (ht hx) (hb.1 hx)
  isCofinal b := by
    obtain ⟨x,hx⟩ := exists_gt (max a b)
    exact ⟨x,(le_max_left _ _).trans_lt hx, (le_max_right _ _).trans hx.le⟩

section
variable [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K] [Nonempty K] [NoMaxOrder K] [Infinite K]
attribute [local instance] WellFoundedLT.toOrderBot WellFoundedLT.conditionallyCompleteLinearOrderBot

lemma rich_all (h : #K < #A) : Rich K (univ : Set A) := by
  intro f
  have hω : cof A ≠ ℵ₀ := by
    rw [cof_eq_cardinalMk]
    exact (aleph0_le_mk K |>.trans_lt h).ne'
  have hc := IsClub.diag hω (f := fun x => Ioi (f x)) fun _ => tailClub _
  have htype := (ord_lt_ord.mpr h).le
  rw [ord_cardinalMk, ord_cardinalMk] at htype
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp htype
  let g : K → A := fun i => (enum _ hc.isCofinal (e i)).val
  have hmono : StrictMono g := by
    intro i j hij
    exact (enum _ hc.isCofinal).strictMono (e.map_rel_iff.mpr hij)
  have hb : BddAbove (range g) := by
    obtain ⟨b, hb⟩ := boundFn h g
    exact ⟨b, by rintro _ ⟨i,rfl⟩; exact (hb i).le⟩
  let d := sSup (range g)
  have hlu : IsLUB (range g) d := isLUB_csSup (range_nonempty _) hb
  refine ⟨d, mem_univ _, ?_, hc.isLUB_mem ?_ (range_nonempty _) hlu⟩
  · intro s hs hsd
    have hb' (x : s) : ∃ i, x.val < g i := by
      obtain ⟨_,⟨i,rfl⟩,hx,_⟩ := hlu.exists_between (hsd x x.2)
      exact ⟨i,hx⟩
    choose a ha using hb'
    obtain ⟨i, hi⟩ := boundFn hs a
    obtain ⟨j,hj⟩ := exists_gt i
    exact ⟨g i, (hmono hj).trans_le (hlu.1 ⟨j,rfl⟩), fun x hx =>
      (ha ⟨x,hx⟩).trans (hmono (hi _))⟩
  · rintro _ ⟨i,rfl⟩
    exact Subtype.property _
end

lemma Rich.mono {s t : Set A} (hs : Rich K s) (hst : s ⊆ t) : Rich K t := by
  intro f
  obtain ⟨d,hd,h⟩ := hs f
  exact ⟨d,hst hd,h⟩

lemma Rich.avoid [Infinite K] {s : Set A} (hs : Rich K s) (f : A → A) (x : A) :
    ∃ d ∈ s, High K d ∧ x < d ∧ ∀ y < d, f y < d := by
  obtain ⟨d,hd,h,hf⟩ := hs (fun y => max x (f y))
  obtain ⟨u,hu⟩ := h.some
  exact ⟨d,hd,h, (le_max_left _ _).trans_lt (hf u hu),
    fun y hy => (le_max_right _ _).trans_lt (hf y hy)⟩

lemma rich_union (h : #J < #A) {s : J → Set A} (hr : Rich K (⋃ j, s j)) :
    ∃ j, Rich K (s j) := by
  by_contra! hn
  unfold Rich at hn
  push Not at hn
  choose f hf using hn
  choose g hg using fun x => boundFn h (fun j => f j x)
  obtain ⟨d,hd,h,hg'⟩ := hr g
  obtain ⟨j,hj⟩ := mem_iUnion.mp hd
  obtain ⟨x,hx,h'⟩ := hf j d hj h
  exact h'.not_gt ((hg x j).trans (hg' _ hx))

lemma press {s : Set A} (hs : Rich K s) (P : A → A → Prop)
    (hp : ∀ d ∈ s, High K d → ∃ x < d, P d x) :
    ∃ x, ∀ a, ∃ d ∈ s, High K d ∧ a < d ∧ P d x := by
  by_contra!
  choose f hf using this
  obtain ⟨d,hd,h,hf'⟩ := hs f
  obtain ⟨x,hx,hp'⟩ := hp d hd h
  exact hf x d hd h (hf' _ hx) hp'


lemma pigeon (h : #J < #A) (s : Set A) (hs : ∀ a, ∃ b ∈ s, a < b)
    (f : A → J) : ∃ i, ∀ a, ∃ b ∈ s, a < b ∧ f b = i := by
  choose g hg hg' using hs
  obtain ⟨i,hi⟩ := often h (fun a => f (g a))
  refine ⟨i, fun a => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hi a
  exact ⟨g b, hg _, hb.trans (hg' _), hb'⟩

def enumBelow (h : #A = succ #K) (a : A) : (Iio a) ↪ K := by
  have ht := mk_Iio_lt a (ord_cardinalMk (α := A))
  rw [h, lt_succ_iff] at ht
  exact ((le_def _ _).mp ht).some

section
variable [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K] [Nonempty K] [NoMaxOrder K]
  [Infinite K]

lemma partition (h : #A = succ #K) [Nonempty J] (hj : #J ≤ #A) :
    ∃ tag : A → J, ∀ i, Rich K {x | tag x = i} := by
  classical
  have hk : #K < #A := by rw [h]; exact lt_succ _
  let C (x : A) (i : K) := {y : A | ∃ hy : x < y, enumBelow h y ⟨x,hy⟩ = i}
  have hC (x : A) : ∃ i, Rich K (C x i) := by
    apply rich_union hk
    intro f
    obtain ⟨d,_,hd,hx,hf⟩ := (rich_all hk).avoid f x
    exact ⟨d,mem_iUnion.mpr ⟨_,hx,rfl⟩,hd,hf⟩
  choose p hp using hC
  obtain ⟨i,hi⟩ := often hk p
  let s := {x | p x = i}
  have hs : IsCofinal s := fun a => by
    obtain ⟨x,hx,he⟩ := hi a
    exact ⟨x,he,hx.le⟩
  obtain ⟨e⟩ := (le_def J A).mp hj
  let a (j : J) := (enum s hs (e j)).val
  have ha (j : J) : Rich K (C (a j) i) := by
    have eq : p (a j) = i := (enum s hs (e j)).property
    exact eq ▸ hp (a j)
  let R (y : A) (j : J) := y ∈ C (a j) i
  let f (y : A) := if hy : ∃ j, R y j then hy.choose else Classical.arbitrary J
  refine ⟨f, fun j => (ha j).mono ?_⟩
  intro y hy
  change f y = j
  have hex : ∃ j, R y j := ⟨j,hy⟩
  dsimp [f]
  rw [dite_eq_left hex]
  obtain ⟨ha',he'⟩ := hex.choose_spec
  obtain ⟨hb',hf'⟩ := hy
  have heq := congrArg (fun z : Iio y => z.val) ((enumBelow h y).injective (he'.trans hf'.symm))
  exact e.injective ((enum s hs).injective (Subtype.ext heq))

end

lemma finite_lt {T : Type} [Finite T] {K : Type} [Infinite K] : #T < #K :=
  (lt_aleph0_of_finite _).trans_le (aleph0_le_mk K)

lemma small (h : ℵ₀ < #A) {J : Type} [Countable J] : #J < #A :=
  (mk_le_aleph0_iff.mpr inferInstance).trans_lt h

lemma finiteBound {T : Type} [Finite T] [Infinite A] (f : T → A) : ∃ a, ∀ i, f i < a :=
  boundFn finite_lt f

lemma finiteNat {T : Type} [Finite T] (f : T → ℕ) : ∃ a, ∀ i, f i < a :=
  finiteBound f


lemma richReflect [Infinite K] {s : Set A} (hs : Rich K s) {T : Type}
    (h : #T < #A) (P : T → A → Prop) (g : A → A) :
    ∃ d ∈ s, High K d ∧ (∀ x < d, g x < d) ∧ ∀ t y, d < y → P t y →
    ∀ x < d, ∃ z, x < z ∧ z < d ∧ P t z := by
  have help (x : A) (t : T) : ∃ w, (∃ y, x < y ∧ P t y) → x < w ∧ P t w := by
    by_cases hx : ∃ y, x < y ∧ P t y
    · exact ⟨hx.choose, fun _ => hx.choose_spec⟩
    · exact ⟨x, fun hy => (hx hy).elim⟩
  choose k hk using help
  choose f hf using fun x => boundFn h (k x)
  obtain ⟨d, hd, h', he⟩ := hs (fun x => max (g x) (f x))
  refine ⟨d,hd,h',fun x hx => (le_max_left _ _).trans_lt (he x hx),?_⟩
  intro t y hy hp x hx
  have h' := hk x t ⟨y,hx.trans hy,hp⟩
  exact ⟨k x t,h'.1,(hf x t).trans ((le_max_right _ _).trans_lt (he x hx)),h'.2⟩

end ProdMin.Strong
