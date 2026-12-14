import K1341.TreeDefs
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Set.Basic

/-!
# Segments in the public tree metric

These lemmas derive the geometric segment properties from the metric
formulation used in `TreeFree`. They use no divisibility assumption on Λ.
-/

namespace K1341.TreeMetric

variable {X Λ : Type} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]

/-- The points for which the triangle inequality through the point is sharp. -/
def segment (d : X → X → Λ) (x y : X) : Set X :=
  {p | d x p + d p y = d x y}

variable {d : X → X → Λ} {x y z p q : X}

theorem reverse (hd : TreeMetric d) (hp : p ∈ segment d x y) : p ∈ segment d y x := by
  change d y p + d p x = d y x
  rw [hd.symm y p, hd.symm p x, add_comm, hd.symm y x]
  exact hp

private theorem remaining (hp : p ∈ segment d x y) (hq : q ∈ segment d x y)
    (hle : d x p ≤ d x q) : d q y ≤ d p y := by
  change d x p + d p y = d x y at hp
  change d x q + d q y = d x y at hq
  apply (add_le_add_iff_left (d x p)).mp
  exact (add_le_add hle le_rfl).trans (by rw [hp, hq])

private theorem remaining_lt (hp : p ∈ segment d x y) (hq : q ∈ segment d x y)
    (hlt : d x p < d x q) : d q y < d p y := by
  change d x p + d p y = d x y at hp
  change d x q + d q y = d x y at hq
  apply lt_of_not_ge
  intro h
  have h' := ((add_lt_add_iff_right (d p y)).mpr hlt).trans_le
    ((add_le_add_iff_left _).mpr h)
  rw [hp, hq] at h'
  exact (lt_irrefl _) h'

/-- The four-point inequality makes the distance from the left endpoint
an order parameter for the segment. -/
theorem between_of_le (hd : TreeMetric d) (hp : p ∈ segment d x y)
    (hq : q ∈ segment d x y) (hle : d x p ≤ d x q) : p ∈ segment d x q := by
  have h := hd.four_point p q x y
  rw [hd.symm p x, hd.symm q x, add_comm (d p y),
    max_eq_right (add_le_add hle (remaining hp hq hle))] at h
  change d x p + d p y = d x y at hp
  rw [← hp, ← add_assoc, add_comm (d p q)] at h
  exact le_antisymm ((add_le_add_iff_right _).mp h) (hd.triangle x p q)

theorem segment_distance (hd : TreeMetric d) (hp : p ∈ segment d x y)
    (hq : q ∈ segment d x y) : d p q = |d x p - d x q| := by
  have aux {a b : X} (ha : a ∈ segment d x y) (hb : b ∈ segment d x y)
      (hle : d x a ≤ d x b) : d a b = |d x b - d x a| := by
    have h : d x a + d a b = d x b := hd.between_of_le ha hb hle
    rw [add_comm] at h
    rw [sub_eq_of_eq_add h.symm, abs_of_nonneg (hd.nonneg a b)]
  rcases le_total (d x p) (d x q) with h | h
  · rw [abs_sub_comm]
    exact aux hp hq h
  · rw [hd.symm p q]
    exact aux hq hp h

/-- Every parameter in the closed interval specifies exactly one point. -/
theorem unique_point (hd : TreeMetric d) (x y : X) (t : Λ) (ht : 0 ≤ t) (ht' : t ≤ d x y) :
    ∃! p, d x p = t ∧ p ∈ segment d x y := by
  obtain ⟨p,hp,hp'⟩ := hd.geodesic x y t ht ht'
  refine ⟨p, ⟨hp,hp'⟩, ?_⟩
  rintro q ⟨hq,hq'⟩
  apply (hd.eq_zero q p).mp
  rw [hd.segment_distance hq' hp', hq, hp, sub_self, abs_zero]

/-- The segment is precisely the image of an isometric ordered interval,
parametrized by distance from the first endpoint. -/
theorem segment_isometry (hd : TreeMetric d) (x y : X) :
    ∃ f : {t : Λ // 0 ≤ t ∧ t ≤ d x y} → X,
      (∀ t, d x (f t) = t.val ∧ f t ∈ segment d x y) ∧
      (∀ s t, d (f s) (f t) = |s.val - t.val|) ∧
      Set.range f = segment d x y := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun t : {t : Λ // 0 ≤ t ∧ t ≤ d x y} =>
    (hd.unique_point x y t.val t.property.1 t.property.2).exists
  refine ⟨f, hf, ?_, Set.ext fun q => ?_⟩
  · intro s t
    rw [hd.segment_distance (hf s).2 (hf t).2, (hf s).1, (hf t).1]
  · constructor
    · rintro ⟨t,rfl⟩
      exact (hf t).2
    · intro hq
      have hle : d x q ≤ d x y :=
        (le_add_of_nonneg_right (hd.nonneg q y)).trans_eq hq
      let t : {t : Λ // 0 ≤ t ∧ t ≤ d x y} := ⟨d x q, hd.nonneg x q, hle⟩
      exact ⟨t, (hd.unique_point x y _ (hd.nonneg x q) hle).unique (hf t) ⟨rfl,hq⟩⟩

private theorem subsegment (hd : TreeMetric d) (hp : p ∈ segment d x q)
    (hq : q ∈ segment d x y) : p ∈ segment d x y := by
  change d x p + d p q = d x q at hp
  change d x q + d q y = d x y at hq
  apply le_antisymm _ (hd.triangle x p y)
  exact (add_le_add le_rfl (hd.triangle p q y)).trans_eq (by rw [← add_assoc, hp, hq])

/-- Two segments with a common endpoint intersect in a segment. -/
theorem segment_intersection (hd : TreeMetric d) (x y z : X) :
    ∃ m, segment d x y ∩ segment d x z = segment d x m := by
  obtain ⟨m, hxy, hyz, hzx⟩ := hd.median x y z
  have hxz : m ∈ segment d x z := hd.reverse hzx
  refine ⟨m, Set.ext fun p => ?_⟩
  constructor
  · rintro ⟨hpy,hpz⟩
    apply hd.between_of_le hpy hxy
    apply le_of_not_gt
    intro hlt
    have hmy := remaining_lt (show m ∈ segment d x y from hxy) hpy hlt
    have hmz := remaining_lt hxz hpz hlt
    rw [hd.symm p y, hd.symm m y] at hmy
    have h := add_lt_add hmy hmz
    rw [hyz] at h
    exact (not_lt_of_ge (hd.triangle y p z)) h
  · exact fun hp => ⟨hd.subsegment hp hxy, hd.subsegment hp hxz⟩

/-- Segments meeting only at the common endpoint concatenate. -/
theorem segment_concatenation (hd : TreeMetric d)
    (h : ∀ p, p ∈ segment d x y → p ∈ segment d x z → p = x) :
    segment d y x ∪ segment d x z = segment d y z := by
  obtain ⟨m,hxy,hyz,hzx⟩ := hd.median x y z
  have hm := h m hxy (hd.reverse hzx)
  subst m
  have hx : x ∈ segment d y z := hyz
  apply Set.ext
  intro p
  constructor
  · rintro (hp | hp)
    · exact hd.subsegment hp hx
    · exact hd.reverse (hd.subsegment (hd.reverse hp) (hd.reverse hx))
  · intro hp
    rcases le_total (d y p) (d y x) with hle | hle
    · exact Or.inl (hd.between_of_le hp hx hle)
    · have h' := remaining hx hp hle
      rw [hd.symm p z, hd.symm x z] at h'
      exact Or.inr (hd.reverse (hd.between_of_le (hd.reverse hp) (hd.reverse hx) h'))

/-- An isometric map from the ordered interval into the space, with
the two given endpoints. -/
def IsGeodesic (d : X → X → Λ) (x y : X)
    (f : {t : Λ // 0 ≤ t ∧ t ≤ d x y} → X) : Prop :=
  (∀ t, t.val = 0 → f t = x) ∧ (∀ t, t.val = d x y → f t = y) ∧
  ∀ s t, d (f s) (f t) = |s.val - t.val|

private theorem geodesic_point (hd : TreeMetric d)
    {f : {t : Λ // 0 ≤ t ∧ t ≤ d x y} → X} (hf : IsGeodesic d x y f)
    (t : {t : Λ // 0 ≤ t ∧ t ≤ d x y}) : d x (f t) = t.val ∧ f t ∈ segment d x y := by
  have hx := hf.2.2 ⟨0, le_rfl, hd.nonneg x y⟩ t
  have hy := hf.2.2 ⟨d x y, hd.nonneg x y, le_rfl⟩ t
  rw [hf.1 _ rfl] at hx
  rw [hf.2.1 _ rfl, hd.symm y (f t)] at hy
  change d x (f t) = |0 - t.val| at hx
  change d (f t) y = |d x y - t.val| at hy
  rw [abs_sub_comm, sub_zero, abs_of_nonneg t.property.1] at hx
  rw [abs_of_nonneg (sub_nonneg.mpr t.property.2)] at hy
  refine ⟨hx, ?_⟩
  change d x (f t) + d (f t) y = d x y
  rw [hx, hy, add_comm, sub_add_cancel]

/-- Every isometric interval with these endpoints is the entire segment. -/
theorem geodesic_image (hd : TreeMetric d) {f : {t : Λ // 0 ≤ t ∧ t ≤ d x y} → X}
    (hf : IsGeodesic d x y f) : Set.range f = segment d x y := by
  obtain ⟨g,hg,_,hr⟩ := hd.segment_isometry x y
  have hfg : f = g := by
    funext t
    exact (hd.unique_point x y t.val t.property.1 t.property.2).unique
      (hd.geodesic_point hf t) (hg t)
  rw [hfg, hr]

/-- The endpoints determine a unique parametrized geodesic. -/
theorem unique_geodesic (hd : TreeMetric d) (x y : X) :
    ∃! f, IsGeodesic d x y f := by
  obtain ⟨f,hf,hi,_⟩ := hd.segment_isometry x y
  refine ⟨f, ⟨?_, ?_, hi⟩, ?_⟩
  · intro t ht
    exact ((hd.eq_zero x (f t)).mp ((hf t).1.trans ht)).symm
  · intro t ht
    apply (hd.eq_zero (f t) y).mp
    have h : d x (f t) + d (f t) y = d x y := (hf t).2
    rw [(hf t).1, ht] at h
    exact add_left_cancel (h.trans (add_zero (d x y)).symm)
  · intro g hg
    funext t
    exact (hd.unique_point x y t.val t.property.1 t.property.2).unique
      (hd.geodesic_point hg t) (hf t)

end K1341.TreeMetric
