import Mathlib

/-! Back-and-forth with a prescribed color in every open interval.
Adapted from David Wärn's Mathlib/Order/CountableDenseLinearOrder.lean
(Apache 2.0, 2020). The cofinal sets require color preservation as well. -/
namespace K2180.Inflation.Colored
open Order
noncomputable section

variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

structure Rich (c : X → Ordering) : Prop where
  lower : ∀ x k, ∃ a, a < x ∧ c a = k
  upper : ∀ x k, ∃ a, x < a ∧ c a = k
  between : ∀ x y, x < y → ∀ k, ∃ a, x < a ∧ a < y ∧ c a = k

variable {c : X → Ordering} {d : Y → Ordering}

lemma squeeze [Nonempty X] (h : Rich c) (l r : Finset X)
    (e : ∀ x ∈ l, ∀ y ∈ r, x < y) (k : Ordering) :
    ∃ z, c z = k ∧ (∀ x ∈ l, x < z) ∧ ∀ y ∈ r, z < y := by
  by_cases hl : l.Nonempty
  · by_cases hr : r.Nonempty
    · obtain ⟨a,u,v,w⟩ := h.between _ _ (e _ (l.max'_mem hl) _ (r.min'_mem hr)) k
      exact ⟨a,w,fun x hx => (l.le_max' x hx).trans_lt u,
        fun y hy => v.trans_le (r.min'_le y hy)⟩
    obtain ⟨a,u,w⟩ := h.upper (l.max' hl) k
    exact ⟨a,w,fun x hx => (l.le_max' x hx).trans_lt u,fun y hy => (hr ⟨y,hy⟩).elim⟩
  by_cases hr : r.Nonempty
  · obtain ⟨a,v,w⟩ := h.lower (r.min' hr) k
    exact ⟨a,w,fun x hx => (hl ⟨x,hx⟩).elim,fun y hy => v.trans_le (r.min'_le y hy)⟩
  obtain ⟨a,_,w⟩ := h.lower (Classical.arbitrary X) k
  exact ⟨a,w,fun x hx => (hl ⟨x,hx⟩).elim,fun y hy => (hr ⟨y,hy⟩).elim⟩

abbrev Part (c : X → Ordering) (d : Y → Ordering) :=
  {f : PartialIso X Y // ∀ p ∈ f.val, c p.1 = d p.2}

def blank (c : X → Ordering) (d : Y → Ordering) : Part c d :=
  ⟨⟨∅,fun p hp => (Finset.notMem_empty p hp).elim⟩, fun p hp => (Finset.notMem_empty p hp).elim⟩

lemma across [Nonempty Y] (h : Rich d) (f : Part c d) (x : X) :
    ∃ y, c x = d y ∧ ∀ p ∈ f.val.val, cmp p.1 x = cmp p.2 y := by
  by_cases hb : ∃ b, (x,b) ∈ f.val.val
  · obtain ⟨b,t⟩ := hb
    exact ⟨b,f.property _ t,fun p hp => f.val.property _ hp _ t⟩
  let l := {p ∈ f.val.val | p.fst < x}.image Prod.snd
  let r := {p ∈ f.val.val | x < p.fst}.image Prod.snd
  have e : ∀ a ∈ l, ∀ b ∈ r, a < b := by
    intro a ha b hbb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hbb
    obtain ⟨p₁,p₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨q₁,q₂⟩ := Finset.mem_filter.mp hq
    exact (lt_iff_lt_of_cmp_eq_cmp (f.val.property _ p₁ _ q₁)).mp (p₂.trans q₂)
  obtain ⟨y,ey,ly,yr⟩ := squeeze h l r e (c x)
  refine ⟨y,ey.symm,?_⟩
  rintro ⟨a,b⟩ hp
  have ne : a ≠ x := fun he => hb ⟨b,he ▸ hp⟩
  rcases lt_or_gt_of_ne ne with ha|ha
  · have hk : b < y := ly b (Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨hp,ha⟩,rfl⟩)
    rw [← cmp_eq_lt_iff] at ha hk
    exact ha.trans hk.symm
  · have hk : y < b := yr b (Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨hp,ha⟩,rfl⟩)
    rw [← cmp_eq_gt_iff] at ha hk
    exact ha.trans hk.symm

def forth [Nonempty Y] (c : X → Ordering) (h : Rich d) (x : X) : Cofinal (Part c d) where
  carrier := {f | ∃ y, (x,y) ∈ f.val.val}
  isCofinal f := by
    obtain ⟨y,e,eq⟩ := across h f x
    refine ⟨⟨⟨insert (x,y) f.val.val,?_⟩,?_⟩,⟨y,Finset.mem_insert_self _ _⟩,Finset.subset_insert _ _⟩
    · intro p hp q hq
      rcases Finset.mem_insert.mp hp with rfl|a <;> rcases Finset.mem_insert.mp hq with rfl|b
      · simp
      · rw [cmp_eq_cmp_symm]; exact eq _ b
      · exact eq _ a
      · exact f.val.property _ a _ b
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|a
      · exact e
      exact f.property _ a

def swap (f : Part c d) : Part d c := by
  refine ⟨f.val.comm,?_⟩
  intro p hp
  change p ∈ f.val.val.image (Equiv.prodComm _ _) at hp
  obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hp
  exact (f.property _ h).symm

lemma swap_mem (f : Part c d) (x : X) (y : Y) :
    (y,x) ∈ (swap f).val.val ↔ (x,y) ∈ f.val.val := by
  change (y,x) ∈ f.val.val.image (Equiv.prodComm _ _) ↔ _
  rw [← Finset.mem_coe, Finset.coe_image, Equiv.image_eq_preimage_symm]
  rfl

def back [Nonempty X] (h : Rich c) (d : Y → Ordering) (y : Y) : Cofinal (Part c d) where
  carrier := {f | ∃ x, (x,y) ∈ f.val.val}
  isCofinal f := by
    obtain ⟨g,⟨x,hx⟩,he⟩ := (forth d h y).isCofinal (swap f)
    refine ⟨swap g,⟨x,(swap_mem g _ _).mpr hx⟩,?_⟩
    change f.val.val ⊆ (swap g).val.val
    change (swap f).val.val ⊆ g.val.val at he
    rintro ⟨a,b⟩ hmem
    exact (swap_mem g _ _).mpr (he ((swap_mem f _ _).mpr hmem))

theorem iso [Countable X] [Countable Y] [Nonempty X] [Nonempty Y] (h : Rich c) (k : Rich d) :
    ∃ e : X ≃o Y, ∀ x, c x = d (e x) := by
  cases nonempty_encodable X
  cases nonempty_encodable Y
  let R : X ⊕ Y → Cofinal (Part c d) := Sum.elim (forth c k) (back h d)
  let I := idealOfCofinals (blank c d) R
  have H (x : X) : ∃ y, ∃ f ∈ I, (x,y) ∈ f.val.val := by
    obtain ⟨f,⟨y,hf⟩,hi⟩ := cofinal_meets_idealOfCofinals (blank c d) R (Sum.inl x)
    exact ⟨y,f,hi,hf⟩
  have K (y : Y) : ∃ x, ∃ f ∈ I, (x,y) ∈ f.val.val := by
    obtain ⟨f,⟨x,hf⟩,hi⟩ := cofinal_meets_idealOfCofinals (blank c d) R (Sum.inr y)
    exact ⟨x,f,hi,hf⟩
  choose a ha using H
  choose b hb using K
  refine ⟨OrderIso.ofCmpEqCmp a b ?_,?_⟩
  · intro x y
    obtain ⟨f,hf,px⟩ := ha x
    obtain ⟨g,hg,py⟩ := hb y
    obtain ⟨m,_,u,v⟩ := I.directed _ hf _ hg
    change f.val.val ⊆ m.val.val at u
    change g.val.val ⊆ m.val.val at v
    exact m.val.property _ (u px) _ (v py)
  · intro x
    obtain ⟨f,_,px⟩ := ha x
    exact f.property _ px

#print axioms iso
end
end K2180.Inflation.Colored
