import Kourovka1019.Defs

/-! The two principal constructions, directly from ring operations. -/
set_option autoImplicit false
universe u
namespace Levchuk

variable {R : Type u} [NonUnitalRing R]

@[simp] theorem zero_circ (x : R) : circ 0 x = x := by simp [circ]
@[simp] theorem circ_zero (x : R) : circ x 0 = x := by simp [circ]

theorem ca (x y z : R) : circ (circ x y) z = circ x (circ y z) := by
  simp only [circ, add_mul, mul_add, mul_assoc]
  abel

theorem flipInv (h : Radical R) {x y : R} (e : circ x y = 0) : circ y x = 0 := by
  obtain ⟨z, _, ez⟩ := h x
  have ey : y = z := by
    calc
      y = circ (circ z x) y := by rw [ez, zero_circ]
      _ = z := by rw [ca, e, circ_zero]
  rw [ey, ez]

theorem memD (x : R) : x ∈ D x :=
  AddSubgroup.subset_closure (Set.mem_range.mpr ⟨[], rfl⟩)

theorem dLie (x : R) : LieSet (D x : Set R) := by
  refine ⟨(D x).zero_mem, fun _ ha => (D x).neg_mem ha,
    fun _ ha _ hb => (D x).add_mem ha hb, ?_⟩
  intro a ha r
  let f : R →+ R :=
    { toFun := fun t => bracket t r
      map_zero' := by simp [bracket]
      map_add' := by intros; simp only [bracket, add_mul, mul_add]; abel }
  have le : D x ≤ (D x).comap f := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨rs, rfl⟩
    change bracket (rs.foldl bracket x) r ∈ D x
    apply AddSubgroup.subset_closure
    exact ⟨rs ++ [r], by simp [List.foldl_append]⟩
  exact le ha

theorem dLeast {x : R} {S : Set R} (hs : LieSet S) (hx : x ∈ S) :
    (D x : Set R) ⊆ S := by
  let H : AddSubgroup R :=
    { carrier := S
      zero_mem' := hs.1
      add_mem' := fun {a b} ha hb => hs.2.2.1 a ha b hb
      neg_mem' := fun {a} ha => hs.2.1 a ha }
  change D x ≤ H
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨rs, rfl⟩
  change rs.foldl bracket x ∈ S
  induction rs generalizing x with
  | nil => exact hx
  | cons r rs ih => exact ih (hs.2.2.2 x hx r)

open Relation

theorem shift {x s t : R} (p : EqvGen (Edge x) s t) (a b : R) :
    EqvGen (Edge x) (circ (circ a s) b) (circ (circ a t) b) := by
  induction p with
  | rel s t e =>
    obtain ⟨u, v, rfl, rfl⟩ := e
    apply EqvGen.rel
    exact ⟨circ a u, circ v b, by simp only [ca], by simp only [ca]⟩
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact EqvGen.trans _ _ _ ih jk

theorem memC (x : R) : x ∈ C x := by
  apply EqvGen.rel
  exact ⟨0, 0, by simp, by simp⟩

theorem cNormal (x : R) : CircleNormal (C x) := by
  refine ⟨EqvGen.refl _, ?_, ?_, ?_⟩
  · intro a ha b hb
    exact EqvGen.trans _ _ _ ha (by simpa only [circ_zero] using shift (x := x) hb a 0)
  · intro a ha b e
    have hp := shift (x := x) ha 0 b
    change EqvGen (Edge x) 0 b
    simpa only [zero_circ, e] using EqvGen.symm _ _ hp
  · intro a ha r s e
    change EqvGen (Edge x) 0 (circ (circ r a) s)
    simpa only [circ_zero, e] using shift (x := x) ha r s

theorem cLeast (h : Radical R) {x : R} {S : Set R} (hs : CircleNormal S)
    (hx : x ∈ S) : C x ⊆ S := by
  have step : ∀ a b : R, circ a b ∈ S ↔ circ (circ a x) b ∈ S := by
    intro a b
    obtain ⟨s, has, hsa⟩ := h a
    have hk := hs.2.2.2 x hx a s has
    have he : circ (circ (circ a x) s) (circ a b) = circ (circ a x) b := by
      rw [ca, ← ca s, hsa, zero_circ]
    rw [← he]
    refine ⟨fun ht => hs.2.1 _ hk _ ht, fun ht => ?_⟩
    obtain ⟨k, hk₁, hk₂⟩ := h (circ (circ a x) s)
    have hz := hs.2.1 _ (hs.2.2.1 _ hk k hk₁) _ ht
    rwa [← ca, hk₂, zero_circ] at hz
  have allp : ∀ u v : R, EqvGen (Edge x) u v → (u ∈ S ↔ v ∈ S) := by
    intro u v p
    induction p with
    | rel _ _ e => obtain ⟨a, b, rfl, rfl⟩ := e; exact step a b
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  exact fun t ht => (allp 0 t ht).mp hs.1

end Levchuk
