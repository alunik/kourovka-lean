import K228.Statement
import Mathlib.Order.Zorn

namespace K228.Final
universe u
variable {G H : Type u} [Group G] [Group H]

theorem mapN (f : G →* H) {a x : G} (hx : N a x) : N (f a) (f x) := by
  induction hx with
  | conj g => rw [map_mul, map_mul, map_inv]; exact .conj _
  | mul _ _ he hf => rw [map_mul]; exact .mul he hf

theorem invN {a x : G} (hx : N a x) : N a⁻¹ x⁻¹ := by
  induction hx with
  | conj g => simpa only [mul_inv_rev, inv_inv, ← mul_assoc] using
      (N.conj (x := a⁻¹) g)
  | mul _ _ he hf => rw [mul_inv_rev]; exact .mul hf he

theorem selfN (a : G) : N a a := by simpa using (N.conj (x := a) 1)

theorem conjN {a x : G} (g : G) (hx : N a x) : N a (g * x * g⁻¹) := by
  induction hx with
  | conj t => simpa only [mul_inv_rev, mul_assoc] using (N.conj (x := a) (g * t))
  | mul _ _ he hf => simpa only [mul_assoc, inv_mul_cancel_left] using (N.mul he hf)

structure Cone (P : Set G) : Prop where
  avoid : (1 : G) ∉ P
  mul : ∀ {x y}, x ∈ P → y ∈ P → x * y ∈ P
  conj : ∀ g {x}, x ∈ P → g * x * g⁻¹ ∈ P

theorem Cone.mem {P : Set G} (h : Cone P) {a x : G} (ha : a ∈ P) (hx : N a x) :
    x ∈ P := by
  induction hx with
  | conj g => exact h.conj g ha
  | mul _ _ he hf => exact h.mul he hf

theorem largestCone {P : Set G} (hp : Cone P) :
    ∃ Q : Set G, P ⊆ Q ∧ Maximal Cone Q := by
  apply zorn_subset_nonempty {Q : Set G | Cone Q} _ P hp
  intro c hc chain _
  refine ⟨⋃₀ c, ?_, fun t ht => Set.subset_sUnion_of_mem ht⟩
  change Cone _
  constructor
  · rintro ⟨s, hs, h⟩
    exact (show Cone s from hc hs).avoid h
  · rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    rcases chain.total hs ht with h | h
    · exact ⟨t, ht, (show Cone t from hc ht).mul (h hx) hy⟩
    · exact ⟨s, hs, (show Cone s from hc hs).mul hx (h hy)⟩
  · rintro g x ⟨s, hs, hx⟩
    exact ⟨s, hs, (show Cone s from hc hs).conj g hx⟩

/-- The three parts of the enlarged semigroup. -/
inductive Adj (P : Set G) (a : G) : G → Prop
  | old {x} : x ∈ P → Adj P a x
  | new {y} : N a y → Adj P a y
  | mixed {x y} : x ∈ P → N a y → Adj P a (x * y)

variable {P : Set G} {a x y : G}

theorem Adj.conjugate (hp : Cone P) (g : G) (h : Adj P a x) :
    Adj P a (g * x * g⁻¹) := by
  cases h with
  | old hx => exact .old (hp.conj g hx)
  | new hy => exact .new (conjN g hy)
  | mixed hx hy =>
    simpa only [mul_assoc, inv_mul_cancel_left] using
      (Adj.mixed (hp.conj g hx) (conjN g hy))

theorem Adj.prepend (hp : Cone P) (hx : x ∈ P) (hy : Adj P a y) :
    Adj P a (x * y) := by
  cases hy with
  | old h => exact .old (hp.mul hx h)
  | new h => exact .mixed hx h
  | mixed h k => rw [← mul_assoc]; exact .mixed (hp.mul hx h) k

theorem Adj.append (hx : Adj P a x) (hy : N a y) : Adj P a (x * y) := by
  cases hx with
  | old h => exact .mixed h hy
  | new h => exact .new (.mul h hy)
  | mixed h k => rw [mul_assoc]; exact .mixed h (.mul k hy)

theorem Adj.shift (hp : Cone P) (hx : N a x) (hy : Adj P a y) :
    Adj P a (x * y) := by
  simpa only [inv_mul_cancel_right] using (Adj.append (Adj.conjugate hp x hy) hx)

theorem Adj.product (hp : Cone P) (hx : Adj P a x) (hy : Adj P a y) :
    Adj P a (x * y) := by
  cases hx with
  | old h => exact Adj.prepend hp h hy
  | new h => exact Adj.shift hp h hy
  | mixed h k => rw [mul_assoc]; exact Adj.prepend hp h (Adj.shift hp k hy)

theorem obstruction (hp : Maximal Cone P) (ha : a ∉ P) (h1 : ¬ N a 1) :
    ∃ x, N a x ∧ x⁻¹ ∈ P := by
  have h : Adj P a 1 := by
    by_contra hn
    have hq : Cone {x | Adj P a x} :=
      ⟨hn, fun hx hy => Adj.product hp.1 hx hy, fun g {_} hx => Adj.conjugate hp.1 g hx⟩
    have hsub : P ⊆ {x | Adj P a x} := fun _ hx => .old hx
    exact ha (hp.2 hq hsub (show Adj P a a from .new (selfN a)))
  generalize he : (1 : G) = w at h
  cases h with
  | old hx => exact (hp.1.avoid (he.symm ▸ hx)).elim
  | new hn => exact (h1 (he.symm ▸ hn)).elim
  | @mixed x y hx hy =>
    have eq : x = y⁻¹ := by simpa using congrArg (fun t : G => t * y⁻¹) he.symm
    exact ⟨y, hy, eq ▸ hx⟩

def Rel (P : Set G) (x y : G) : Prop := x = y ∨ x⁻¹ * y ∈ P

theorem invRel (hp : Cone P) : BiInvariant G (Rel P) := by
  intro x y g h
  rcases h with rfl | h
  · exact ⟨.inl rfl, .inl rfl⟩
  constructor
  · right; simpa [mul_assoc] using h
  · right; simpa [mul_assoc] using hp.conj g⁻¹ h

theorem transRel (hp : Cone P) {z : G} (h : Rel P x y) (k : Rel P y z) : Rel P x z := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact .inr h
  right
  simpa [mul_assoc] using hp.mul h k

theorem antiRel (hp : Cone P) (h : Rel P x y) (k : Rel P y x) : x = y := by
  rcases h with h | h
  · exact h
  rcases k with k | k
  · exact k.symm
  exact (hp.avoid (by simpa [mul_assoc] using hp.mul h k)).elim

def Spans (P : Set G) : Prop := ∀ x : G, x = 1 ∨ x ∈ P ∨ x⁻¹ ∈ P

theorem totalRel (ht : Spans P) (x y : G) : Rel P x y ∨ Rel P y x := by
  rcases ht (x⁻¹ * y) with he | h | h
  · exact .inl (.inl (inv_mul_eq_one.mp he))
  · exact .inl (.inr h)
  · exact .inr (.inr (by simpa using h))

@[instance_reducible] noncomputable def coneOrder (P : Set G) (hp : Cone P) (ht : Spans P) : LinearOrder G where
  le := Rel P
  le_refl _ := .inl rfl
  le_trans _ _ _ := transRel hp
  le_antisymm _ _ := antiRel hp
  le_total := totalRel ht
  toDecidableLE := Classical.decRel _

def strictPos (p : PartialOrder G) : Set G := {x | p.le 1 x ∧ x ≠ 1}

theorem goodStrict (p : PartialOrder G) (hi : BiInvariant G p.le) :
    Cone (strictPos p) := by
  constructor
  · exact fun h => h.2 rfl
  · rintro x y ⟨hx, hnx⟩ ⟨hy, _⟩
    have hxy : p.le x (x * y) := by simpa using (hi _ _ x hy).1
    exact ⟨p.le_trans _ _ _ hx hxy, fun h => hnx
      (p.le_antisymm _ _ (h ▸ hxy) hx)⟩
  · rintro g x ⟨hx, hnx⟩
    refine ⟨by simpa using (hi _ _ g⁻¹ (hi _ _ g hx).1).2, ?_⟩
    intro h
    apply hnx
    simpa [mul_assoc] using congrArg (fun t => g⁻¹ * t * g) h

section Ordered
variable [LinearOrder G] [MulLeftMono G] [MulRightMono G]

theorem posN (ha : 1 < a) (hx : N a x) : 1 < x := by
  induction hx with
  | conj g => simpa using mul_lt_mul_left (mul_lt_mul_right ha g) g⁻¹
  | mul _ _ he hf => exact one_lt_mul_of_lt_of_le' he hf.le

theorem properN (ha : a ≠ 1) : ¬ N a 1 := by
  intro h
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have hi : 1 < a⁻¹ := by simpa using mul_lt_mul_right hlt a⁻¹
    exact (lt_irrefl (1 : G)) (by simpa using posN hi (invN h))
  · exact (lt_irrefl (1 : G)) (posN hgt h)

theorem extend (inter : ∀ a x y : G, N a x → N a y → Meets x y) : ProOrderable G := by
  intro p hi
  obtain ⟨Q, hsub, hmax⟩ := largestCone (goodStrict p hi)
  have total : Spans Q := by
    intro a
    by_cases ha : a = 1
    · exact .inl ha
    right
    by_contra! hh
    obtain ⟨x, hx, hxi⟩ := obstruction hmax hh.1 (properN ha)
    obtain ⟨u, hu, hui⟩ := obstruction hmax hh.2 (properN (inv_ne_one.mpr ha))
    have hy : N a u⁻¹ := by simpa using invN hu
    obtain ⟨z, hz, hzz⟩ := inter _ _ _ hx hy
    apply hmax.1.avoid
    simpa using hmax.1.mul (hmax.1.mem hxi (invN hz)) (hmax.1.mem hui hzz)
  refine ⟨coneOrder Q hmax.1 total, invRel hmax.1, ?_⟩
  intro x y h
  by_cases he : x = y
  · exact .inl he
  exact .inr (hsub ⟨by simpa using (hi _ _ x⁻¹ h).1, mt inv_mul_eq_one.mp he⟩)

end Ordered
end K228.Final
