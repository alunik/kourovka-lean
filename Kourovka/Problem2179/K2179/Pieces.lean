import K2179.Types
import K2179.Coarsen
import K2179.Colouring

/-! Two finite products indexed by oriented types. A cut not assigned
to the given parent is represented by a trivial slot. -/
namespace K2179.Spacing.Selection
open K2179.Barriers K2179.Colouring
noncomputable section
open Classical
variable {P : ℤ → Prop} {D z : ℝ} {k : ℕ} (L : Selection P D)

def region (i : L.ParentId) : Tile :=
  ⟨coord (L.start i),coord (L.stop i),coord_mono (L.next i).2.2.1.le⟩

def boundary (c : L.Cut) : Tile := around (L.cut c) L.pos

def span (j : L.ParentId) : Option Bool → Tile
  | none => L.region j
  | some b => L.boundary (L.face j b)

def task (J R : Line) (j : L.ParentId) : Option Bool → Line
  | none => R
  | some b => if L.owns j b then J else 1

theorem covers (x : ℝ) : ∃ i, x ∈ (L.region i).carrier := by
  have h : ¬ L.Q (2*⌊x⌋+1) := fun e => by have := L.cuts.even _ e; omega
  obtain ⟨i,hi⟩ := L.contains_of_not_cut h
  unfold Contains at hi
  have e : L.start i ≤ 2*⌊x⌋ := by omega
  have f : 2*⌊x⌋+2 ≤ L.stop i := by omega
  have e' : (L.start i : ℝ) ≤ 2*(⌊x⌋ : ℝ) := by exact_mod_cast e
  have f' : 2*(⌊x⌋ : ℝ)+2 ≤ L.stop i := by exact_mod_cast f
  refine ⟨i,?_⟩
  change (L.start i : ℝ)/2 ≤ x ∧ x ≤ (L.stop i : ℝ)/2
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

theorem touching {i j : L.ParentId} (h : i ≠ j) {x : ℝ}
    (hx : x ∈ (L.region i).carrier) (hy : x ∈ (L.region j).carrier) :
    ∃ c, x = L.cut c := by
  change coord (L.start i) ≤ x ∧ x ≤ coord (L.stop i) at hx
  change coord (L.start j) ≤ x ∧ x ≤ coord (L.stop j) at hy
  rcases next_cases (L.next i) (L.next j) with e|e|e
  · exact ⟨⟨L.stop i,(L.next i).2.1⟩,le_antisymm hx.2 ((coord_mono e).trans hy.1)⟩
  · exact ⟨⟨L.stop j,(L.next j).2.1⟩,le_antisymm hy.2 ((coord_mono e).trans hx.1)⟩
  · apply (h _).elim
    apply Subtype.ext
    unfold start stop at e
    omega

namespace Types
variable {L} (T : L.Types k z)

def cutKey (i : L.Owned) : T.Color × Bool := (T.color i.val.1,i.val.2)

def all (α : Type) [Finite α] : List α :=
  let _ := Fintype.ofFinite α
  (Finset.univ : Finset α).toList

theorem all_mem {α : Type} [Finite α] (x : α) : x ∈ all α := by
  unfold all
  simp

theorem all_nd (α : Type) [Finite α] : (all α).Nodup := by
  unfold all
  exact Finset.nodup_toList _

def sequence := Colouring.layers (all (T.Color × Bool)) (all T.Color)

structure Split (J R : Line) (y : T.Color × Option Bool → Line) : Prop where
  equation : (T.sequence.map y).prod = J * R
  inside : ∀ i b x, x ∈ (L.span i b).carrier → y (T.color i,b) x = L.task J R i b x
  outside : ∀ c b x, (∀ i, T.color i = c → x ∉ (L.span i b).carrier) → y (c,b) x = x

theorem split (J R : Line) (fixed : ∀ c, R (L.cut c) = L.cut c)
    (edge : ∀ c, J (L.boundary c).lo = (L.boundary c).lo ∧ J (L.boundary c).hi = (L.boundary c).hi)
    (off : ∀ x, (∀ c, x ∉ (L.boundary c).carrier) → J x = x) :
    ∃ y, T.Split J R y := by
  obtain ⟨r,hr,pr⟩ := Colouring.group L.region T.color R (all _) (all_nd _) (fun _ => all_mem _)
    (fun i => ⟨fixed ⟨_,(L.next i).1⟩,fixed ⟨_,(L.next i).2.1⟩⟩)
    (fun i j h x hi hj => by obtain ⟨c,rfl⟩ := L.touching h hi hj; exact fixed c)
    (fun x _ => L.covers x)
  have cov : ∀ x, J x ≠ x → ∃ i, x ∈ (L.boundary (L.ownedCut i)).carrier := by
    intro x hx
    by_contra! h
    apply hx
    apply off
    intro c
    obtain ⟨i,rfl⟩ := L.ownedCut_surjective c
    exact h i
  have sep : ∀ i j, i ≠ j → ∀ x ∈ (L.boundary (L.ownedCut i)).carrier,
      x ∈ (L.boundary (L.ownedCut j)).carrier → J x = x := by
    intro i j h x hi hj
    have hs := L.cuts_spaced _ _ (fun e => h (L.ownedCut_injective e))
    unfold boundary at hi hj
    rcases hs with e|e <;> linarith [hi.1,hi.2,hj.1,hj.2]
  obtain ⟨u,hu,pu⟩ := Colouring.group (fun i => L.boundary (L.ownedCut i))
    T.cutKey J (all _) (all_nd _) (fun _ => all_mem _) (fun i => edge _) sep cov
  refine ⟨combine u r,?_,?_,?_⟩
  · unfold sequence
    rw [Colouring.product,pu,pr]
  · rintro i (_|b) x hx
    · exact hr.1 i x hx
    · change u (T.color i,b) x = (if L.owns i b then J else 1 : Line) x
      by_cases h : L.owns i b
      · rw [ite_eq_left h]
        exact hu.1 ⟨(i,b),h⟩ x hx
      · rw [ite_eq_right h]
        apply hu.2
        rintro ⟨⟨⟨j,d⟩,hj⟩,he,_⟩
        change (T.color j,d) = (T.color i,b) at he
        obtain ⟨hc,rfl⟩ := Prod.mk.inj he
        exact h ((T.owns_iff hc _).mp hj)
  · rintro c (_|b) x hx
    · apply hr.2
      rintro ⟨i,hi,he⟩
      exact hx i hi he
    · apply hu.2
      rintro ⟨⟨⟨j,d⟩,hj⟩,he,hm⟩
      change (T.color j,d) = (c,b) at he
      obtain ⟨hc,rfl⟩ := Prod.mk.inj he
      exact hx j hc hm

#print axioms split
end Types
end
end K2179.Spacing.Selection
