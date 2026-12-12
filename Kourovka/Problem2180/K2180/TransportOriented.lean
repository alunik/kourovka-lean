import K2180.TransportLayers

/-!
# Assigning the two seam slots in the orientation of each tile

The owner of a cut and the orientation of a tile are separate choices.
A disabled slot has empty support. This permits the same seam to occur
at the same oriented end of two adjacent tiles.
-/
namespace K2180.Transport
open Set
open K2179.Localized (Supported Site)
noncomputable section

namespace Seam

/-- A tag is true if the cut is stored in the tile to its right. -/
def owner (tag : ℤ → Bool) (i : ℤ) := if tag i then i else i-1

/-- The first slot of a positively oriented tile lies at its left end. -/
def atEnd (dir : ℤ → Bool) (slot : Bool) (j : ℤ) := if dir j = slot then j else j+1

theorem distinct (dir : ℤ → Bool) (j : ℤ) :
    atEnd dir true j ≠ atEnd dir false j := by
  cases h : dir j <;> simp [atEnd,h]

theorem allocated (dir tag : ℤ → Bool) (i : ℤ) :
    atEnd dir true (owner tag i) = i ∨ atEnd dir false (owner tag i) = i := by
  cases h : tag i
  · cases e : dir (i-1) <;> simp [owner,atEnd,h,e]
  · cases e : dir i <;> simp [owner,atEnd,h,e]

def domain (t : ℤ → ℝ) (R : ℝ) (dir tag : ℤ → Bool) (slot : Bool) (j : ℤ) : Set ℝ :=
  {x | owner tag (atEnd dir slot j) = j ∧ x ∈ Collar t R (atEnd dir slot j)}

def entry (wall : ℤ → Line) (dir tag : ℤ → Bool) (slot : Bool) (j : ℤ) : Line :=
  if owner tag (atEnd dir slot j) = j then wall (atEnd dir slot j) else 1

variable {t a : ℤ → ℝ} {R : ℝ} {C : Line}

theorem disjoint (hd : Pairwise fun i j => Disjoint (Collar t R i) (Collar t R j))
    (dir tag : ℤ → Bool) (slot : Bool) :
    Pairwise fun i j => Disjoint (domain t R dir tag slot i) (domain t R dir tag slot j) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨hi,hx⟩ ⟨hj,hy⟩
  have e : atEnd dir slot i ≠ atEnd dir slot j := by
    intro h
    exact ne (hi.symm.trans ((congrArg (owner tag) h).trans hj))
  exact Set.disjoint_left.mp (hd e) hx hy

def strip (L : Layers t a R C) (dir tag : ℤ → Bool) (slot : Bool) : Strip where
  box := domain t R dir tag slot
  disjoint := disjoint L.apart dir tag slot
  entry := entry L.wall dir tag slot
  supp j := by
    intro x hx
    unfold entry
    split
    · rename_i he
      exact L.walls _ x (fun h => hx ⟨he,h⟩)
    · rfl

theorem enabled (L : Layers t a R C) (dir tag : ℤ → Bool)
    {i : ℤ} {slot : Bool} (hi : atEnd dir slot (owner tag i) = i)
    {x : ℝ} (hx : x ∈ Collar t R i) :
    (strip L dir tag slot).total x = L.wall i x := by
  have hm : x ∈ (strip L dir tag slot).box (owner tag i) := by
    change x ∈ domain t R dir tag slot (owner tag i)
    exact ⟨congrArg (owner tag) hi,by rw [hi]; exact hx⟩
  rw [Strip.on_box _ hm]
  change entry L.wall dir tag slot (owner tag i) x = _
  simp [entry,hi]

theorem disabled (L : Layers t a R C) (dir tag : ℤ → Bool)
    {i : ℤ} {slot : Bool} (hi : atEnd dir slot (owner tag i) ≠ i)
    {x : ℝ} (hx : x ∈ Collar t R i) :
    (strip L dir tag slot).total x = x := by
  apply Strip.off
  rintro ⟨j,hj,hy⟩
  have eq : atEnd dir slot j = i := by
    by_contra ne
    exact Set.disjoint_left.mp (L.apart ne) hy hx
  exact hi (by rw [(congrArg (owner tag) eq).symm.trans hj,eq])

end Seam


namespace Seam
variable {t a : ℤ → ℝ} {R : ℝ} {C : Line}

theorem split_eq (L : Layers t a R C) (dir tag : ℤ → Bool) :
    (strip L dir tag true).total * (strip L dir tag false).total = paste L.apart L.walls := by
  apply DFunLike.ext
  intro x
  change (strip L dir tag true).total ((strip L dir tag false).total x) = _
  by_cases hx : ∃ i, x ∈ Collar t R i
  · obtain ⟨i,hi⟩ := hx
    rw [paste_on L.apart L.walls i hi]
    rcases allocated dir tag i with h|h
    · have other : atEnd dir false (owner tag i) ≠ i :=
        fun e => distinct dir _ (h.trans e.symm)
      rw [disabled L dir tag other hi,enabled L dir tag h hi]
    have other : atEnd dir true (owner tag i) ≠ i :=
      fun e => distinct dir _ (e.trans h.symm)
    rw [enabled L dir tag h hi,disabled L dir tag other ((L.walls i).maps hi)]
  have off (slot : Bool) : ¬∃ j, x ∈ (strip L dir tag slot).box j :=
    fun ⟨_,hj⟩ => hx ⟨_,hj.2⟩
  rw [Strip.off _ (off false),Strip.off _ (off true),paste_off L.apart L.walls hx]

theorem fits (L : Layers t a R C) (dir tag : ℤ → Bool) (slot : Bool)
    (ht : Chain t) (pos : 0 < R) (j : ℤ) :
    (strip L dir tag slot).box j ⊆ Envelope t R j := by
  intro x hx
  have e : x ∈ Collar t R (atEnd dir slot j) := hx.2
  have h := ht.step j
  unfold atEnd at e
  split at e <;> exact ⟨by linarith [e.1],by linarith [e.2]⟩

/-- Reflection with cut index i ↦ k - i carries the tile j to k - j - 1. -/
theorem reflect_slot (dir : ℤ → Bool) (k j : ℤ)
    (hd : dir (k-j-1) = !dir j) (slot : Bool) :
    atEnd dir slot (k-j-1) = k - atEnd dir slot j := by
  cases slot <;> cases h : dir j <;> simp only [atEnd,hd,h] <;> simp <;> omega

theorem reflect_owner (tag : ℤ → Bool) (k i : ℤ) (ht : tag (k-i) = !tag i) :
    owner tag (k-i) = k - owner tag i - 1 := by
  cases h : tag i <;> simp [owner,ht,h]
  omega

theorem reflect_status (dir tag : ℤ → Bool) (k j : ℤ) (slot : Bool)
    (hd : dir (k-j-1) = !dir j)
    (ht : tag (k-atEnd dir slot j) = !tag (atEnd dir slot j)) :
    owner tag (atEnd dir slot (k-j-1)) = k-j-1 ↔ owner tag (atEnd dir slot j) = j := by
  rw [reflect_slot dir k j hd,reflect_owner tag k _ ht]
  omega

end Seam

variable {t a b : ℤ → ℝ} {R M : ℝ} {C f g : Line}

namespace Layers
variable (L : Layers t a R C)

def oriented (dir tag : ℤ → Bool) : Fin 3 → Strip :=
  ![Seam.strip L dir tag true,Seam.strip L dir tag false,L.middle]

theorem oriented_product (dir tag : ℤ → Bool) :
    (L.oriented dir tag 0).total * (L.oriented dir tag 1).total *
      (L.oriented dir tag 2).total = C := by
  change (Seam.strip L dir tag true).total * (Seam.strip L dir tag false).total *
    L.middle.total = C
  rw [Seam.split_eq]
  exact L.factor

theorem oriented_fits (dir tag : ℤ → Bool) (ht : Chain t) (pos : 0 < R)
    (ea : ∀ i, |a i - t i| ≤ R) (j : Fin 3) (i : ℤ) :
    (L.oriented dir tag j).box i ⊆ Envelope t R i := by
  fin_cases j
  · exact Seam.fits L dir tag true ht pos i
  · exact Seam.fits L dir tag false ht pos i
  · exact L.fits tag ht pos ea 2 i

end Layers

#print axioms Layers.oriented_product
#print axioms Seam.reflect_status


namespace Assignment

variable {τ : Type} {T : τ → Set Site} {π : ℝ → ℝ}
variable (P : Assignment T)

theorem read_oriented {d : ℕ} (L : Layers t a R C) (dir tag : ℤ → Bool)
    (u : History.Tuple d) (w : τ → Fin 3 → Word d)
    (hw : ∀ j i, eval u (w j i) = (L.oriented dir tag i).restrict (P.number j)) :
    eval u (P.join w) = C := by
  have read (i : Fin 3) : eval u (P.phase w i) = (L.oriented dir tag i).total :=
    P.combine_total _ u _ (fun j => hw j i)
  rw [join,History.append,History.append,read,read,read]
  exact L.oriented_product dir tag

theorem oriented_requests {B : τ → Box} (encl : P.Enclosed π B t R) (L : Layers t a R C)
    (dir tag : ℤ → Bool) (ht : Chain t) (pos : 0 < R)
    (ea : ∀ i, |a i - t i| ≤ R) (j : τ) (i : Fin 3) :
    Supported (target π (T j) (B j)) ((L.oriented dir tag i).restrict (P.number j)) := by
  apply supported_mono (P.support _ _)
  rintro x ⟨p,hp⟩
  obtain ⟨z,hz,e⟩ := encl j p (L.oriented_fits dir tag ht pos ea i _ hp)
  exact ⟨p,p.property,z,hz,e⟩

theorem oriented_factorization {B : τ → Box} (encl : P.Enclosed π B t R)
    (ha : Chain a) (hb : Chain b) (ht : Chain t)
    (wide : ∀ i, 4*R < t (i+1) - t i) (pos : 0 < R)
    (size : ∀ i, t (i+1) - t i ≤ M)
    (ea : ∀ i, |a i - t i| ≤ R) (eb : ∀ i, |b i - t i| ≤ R)
    (hp : ∀ i, GapMatch f g (a i) (a (i+1)) (b i) (b (i+1)))
    (dir tag : ℤ → Bool) :
    ∃ (C : Line) (H : τ → Fin 3 → Line),
      C * f * C⁻¹ = g ∧ (∀ i, C (a i) = b i) ∧ (∀ x, |C x - x| ≤ M + 2*R) ∧
      (∀ j i, Supported (target π (T j) (B j)) (H j i)) ∧
      ∀ {d : ℕ} (u : History.Tuple d) (w : τ → Fin 3 → Word d),
        (∀ j i, eval u (w j i) = H j i) → eval u (P.join w) = C := by
  obtain ⟨C,hcuts,hg,hc,⟨L⟩⟩ := bounded_layers ha hb ht wide pos size ea eb hp
  exact ⟨C,fun j i => (L.oriented dir tag i).restrict (P.number j),hg,hcuts,hc,
    P.oriented_requests encl L dir tag ht pos ea,fun u w => P.read_oriented L dir tag u w⟩

end Assignment

#print axioms Assignment.oriented_factorization

end
end K2180.Transport
