import K1169.Actions

set_option autoImplicit false
namespace K1169
open Equiv
universe u v
variable {X : Type u} {Y : Type v}

private def isoConj (f : X ≃ Y) : Perm X ≃ Perm Y where
  toFun g := f.symm.trans (g.trans f)
  invFun h := f.trans (h.trans f.symm)
  left_inv g := by
    apply Equiv.ext
    intro x
    simp
  right_inv h := by
    apply Equiv.ext
    intro y
    simp

private theorem isoConj_mul (f : X ≃ Y) (g h : Perm X) :
    isoConj f (g * h) = isoConj f g * isoConj f h := by
  apply Equiv.ext
  intro y
  simp [isoConj, mul_at]

private theorem squareTransport {f : X ≃ Y} {L : Set (Perm X)} {M : Set (Perm Y)}
    (hf : transports f L M) : transports f (square L) (square M) := by
  intro g
  change g ∈ square L ↔ isoConj f g ∈ square M
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨isoConj f x, (hf x).mp hx, isoConj f y, (hf y).mp hy, (isoConj_mul f x y).symm⟩
  · rintro ⟨u, hu, w, hw, he⟩
    obtain ⟨x, rfl⟩ := (isoConj f).surjective u
    obtain ⟨y, rfl⟩ := (isoConj f).surjective w
    refine ⟨x, (hf x).mpr hu, y, (hf y).mpr hw, (isoConj f).injective ?_⟩
    exact (isoConj_mul f x y).trans he

private theorem meetsTransport {f : X ≃ Y} {e : Set X} {p : Set Y}
    (hf : carries f e p) (g : Perm X) :
    meets e g ↔ meets p (f.symm.trans (g.trans f)) := by
  constructor
  · rintro ⟨x, hx, hg⟩
    refine ⟨f x, (hf x).mpr hx, ?_⟩
    rw [conj_at]
    exact (hf _).mpr hg
  · rintro ⟨y, hy, hg⟩
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [conj_at] at hg
    exact ⟨x, (hf _).mp hy, (hf _).mp hg⟩

-- Postcomposing by a group element lets us align the image of a flag.
private theorem alignTransport {f : X ≃ Y} {G : Subgroup (Perm X)} {H : Subgroup (Perm Y)}
    (hf : transports f (G : Set (Perm X)) (H : Set (Perm Y))) {h : Perm Y} (hh : h ∈ H) :
    transports (f.trans h) (G : Set (Perm X)) (H : Set (Perm Y)) := by
  intro g
  change g ∈ G ↔ h * (f.symm.trans (g.trans f)) * h⁻¹ ∈ H
  refine (hf g).trans ?_
  constructor
  · intro hg
    exact H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh)
  · intro hg
    have hk := H.mul_mem (H.inv_mem hh) (H.mul_mem hg hh)
    rw [mul_assoc _ h⁻¹ h, inv_mul_cancel, mul_one, ← mul_assoc, inv_mul_cancel, one_mul] at hk
    exact hk

-- Any realization has the carrier of the constructed subgroup.
private theorem realizationData (cx : construction X)
    {a b c : X} {D G : Subgroup (Perm X)} {r : Perm X}
    (ha : admissible a b c D r) (hg : realizes G (ball D r)) :
    target G ∧ ∀ g, g ∈ ball D r ↔ g ∈ G ∧ meets (edge a b) g := by
  obtain ⟨K, hk, ht, _, hb⟩ := cx a b c D r ha
  have h : G = K := by
    apply SetLike.ext
    intro g
    exact (hg g).trans (hk g).symm
  subst K
  exact ⟨ht, hb⟩

theorem compareActionsOfConstruction (cx : construction X) (cy : construction Y) :
    invariant X Y := by
  intro a b c D r p q s E t G H ha hp hg hh
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨_, bg⟩ := realizationData cx ha hg
    obtain ⟨ht, bh⟩ := realizationData cy hp hh
    have ef : carries f (edge a b) (edge (f a) (f b)) := carries.toEdge rfl rfl
    have tr : triple (f a) (f b) (f c) :=
      ⟨f.injective.ne ha.1.1, fun h => ha.1.2 ((ef c).mp h)⟩
    obtain ⟨h, hH, eh, hc⟩ := ht.1 (f a) (f b) (f c) p q s tr hp.1
    have aligned := eh.comp ef
    refine ⟨f.trans h, aligned, hc, ?_⟩
    intro g
    rw [bg, bh]
    exact and_congr (alignTransport hf hH g) (meetsTransport aligned g)
  · rintro ⟨f, _, _, hf⟩
    refine ⟨f, ?_⟩
    intro g
    exact (hg g).trans (((squareTransport hf) g).trans (hh _).symm)

theorem compareActions (X : Type u) (Y : Type v) : invariant X Y :=
  compareActionsOfConstruction (construct X) (construct Y)

end K1169
