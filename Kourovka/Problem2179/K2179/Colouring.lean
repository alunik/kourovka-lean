import K2179.Deployment

/-! Group the real factors by their finitely many colours. Adjacent closed
intervals may meet at an endpoint. A colour can also prescribe no operation. -/
namespace K2179.Colouring
open K2179.Barriers
noncomputable section

variable {α ι : Type} {U : Set ℝ} {f : Line}

def Whole (U : Set ℝ) (f : Line) : Prop :=
  ∀ x ∈ U, ∃ t : Tile, x ∈ t.carrier ∧ t.carrier ⊆ U ∧ f t.lo = t.lo ∧ f t.hi = t.hi

theorem restrict (h : Whole U f) :
    ∃ y : Line, (∀ x ∈ U, y x = f x) ∧ (∀ x ∉ U, y x = x) := by
  classical
  let g (x : ℝ) := if x ∈ U then f x else x
  have mono : StrictMono g := by
    intro x y xy
    by_cases hx : x ∈ U
    · rw [show g x = f x from ite_eq_left hx]
      by_cases hy : y ∈ U
      · rw [show g y = f y from ite_eq_left hy]
        exact f.strictMono xy
      · rw [show g y = y from ite_eq_right hy]
        obtain ⟨t,ht,hs,_,hr⟩ := h x hx
        have e : t.hi < y := lt_of_not_ge fun k => hy (hs ⟨ht.1.trans xy.le,k⟩)
        exact (f.monotone ht.2).trans_lt (by rwa [hr])
    · rw [show g x = x from ite_eq_right hx]
      by_cases hy : y ∈ U
      · rw [show g y = f y from ite_eq_left hy]
        obtain ⟨t,ht,hs,hl,_⟩ := h y hy
        have e : x < t.lo := lt_of_not_ge fun k => hx (hs ⟨k,xy.le.trans ht.2⟩)
        exact lt_of_lt_of_le (by rwa [hl]) (f.monotone ht.1)
      · rw [show g y = y from ite_eq_right hy]
        exact xy
  have onto : Function.Surjective g := by
    intro y
    by_cases hy : y ∈ U
    · obtain ⟨t,ht,hs,hl,hr⟩ := h y hy
      have hx : f.symm y ∈ U :=
        hs ⟨f.le_symm_apply.mpr (by rw [hl]; exact ht.1),f.symm_apply_le.mpr (by rw [hr]; exact ht.2)⟩
      exact ⟨_, (show g (f.symm y) = f (f.symm y) from ite_eq_left hx).trans (f.apply_symm_apply y)⟩
    · exact ⟨y,ite_eq_right hy⟩
  exact ⟨StrictMono.orderIsoOfSurjective g mono onto,fun x hx => ite_eq_left hx,fun x hx => ite_eq_right hx⟩

def Zone (R : ι → Tile) (c : ι → α) (a : α) : Set ℝ :=
  {x | ∃ i, c i = a ∧ x ∈ (R i).carrier}

def Pieces (R : ι → Tile) (c : ι → α) (f : Line) (y : α → Line) : Prop :=
  (∀ i x, x ∈ (R i).carrier → y (c i) x = f x) ∧
    ∀ a x, x ∉ Zone R c a → y a x = x

theorem group (R : ι → Tile) (c : ι → α) (f : Line) (l : List α)
    (nd : l.Nodup) (full : ∀ i, c i ∈ l)
    (fixed : ∀ i, f (R i).lo = (R i).lo ∧ f (R i).hi = (R i).hi)
    (overlap : ∀ i j, i ≠ j → ∀ x ∈ (R i).carrier, x ∈ (R j).carrier → f x = x)
    (cover : ∀ x, f x ≠ x → ∃ i, x ∈ (R i).carrier) :
    ∃ y, Pieces R c f y ∧ (l.map y).prod = f := by
  have wh : ∀ a, Whole (Zone R c a) f := by
    rintro a x ⟨i,hi,hx⟩
    exact ⟨R i,hx,fun _ hz => ⟨i,hi,hz⟩,fixed i⟩
  choose y hin hout using fun a => restrict (wh a)
  refine ⟨y,⟨fun i x hx => hin _ x ⟨i,rfl,hx⟩,hout⟩,?_⟩
  apply factor_by_color (U := Zone R c) (F := y) nd (fun a _ => hin a) (fun a _ => hout a)
  · intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact ⟨_,full i,i,rfl,hi⟩
  · rintro a _ b _ e x ⟨i,rfl,hi⟩ ⟨j,rfl,hj⟩
    exact overlap i j (fun h => e (congrArg c h)) x hi hj

def layers (cuts : List (α × Bool)) (tiles : List α) : List (α × Option Bool) :=
  cuts.map (fun i => (i.1,some i.2)) ++ tiles.map (fun i => (i,none))

def combine (cuts : α × Bool → Line) (tiles : α → Line) : α × Option Bool → Line
  | (a,some b) => cuts (a,b)
  | (a,none) => tiles a

theorem product (cuts : List (α × Bool)) (tiles : List α)
    (k : α × Bool → Line) (r : α → Line) :
    ((layers cuts tiles).map (combine k r)).prod = (cuts.map k).prod * (tiles.map r).prod := by
  simp only [layers,List.map_append,List.prod_append,List.map_map]
  rfl

#print axioms group
#print axioms product
end
end K2179.Colouring
