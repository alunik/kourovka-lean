import Cartesian.State

set_option autoImplicit false
universe u
namespace Cartesian
open Subgroup

variable {S G V : Type u} [Group S] [Group G] [Group V]

namespace Lift

variable (H : Subgroup G) (C : Subgroup V) (q : C →* G)

def pull : Subgroup V where
  carrier := {x | ∃ hx : x ∈ C, q ⟨x,hx⟩ ∈ H}
  one_mem' := ⟨C.one_mem, by change q 1 ∈ H; rw [map_one]; exact H.one_mem⟩
  mul_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    refine ⟨C.mul_mem hx hy,?_⟩
    change q (⟨x,hx⟩ * ⟨y,hy⟩) ∈ H
    rw [map_mul]
    exact H.mul_mem px py
  inv_mem' := by
    rintro x ⟨hx,px⟩
    refine ⟨C.inv_mem hx,?_⟩
    change q (⟨x,hx⟩ : C)⁻¹ ∈ H
    rw [map_inv]
    exact H.inv_mem px

def castIn : pull H C q →* C :=
  Subgroup.inclusion (fun _ hx => (show ∃ hx, q ⟨_,hx⟩ ∈ H from hx).choose)

theorem ok (y : pull H C q) : q (castIn H C q y) ∈ H :=
  (show ∃ hy, q ⟨y.val,hy⟩ ∈ H from y.property).choose_spec

def φ : pull H C q →* H :=
  (q.comp (castIn H C q)).codRestrict H (ok H C q)

lemma onto (x : H) (hx : x ∈ q.range.subgroupOf H) :
    ∃ y, φ H C q y = x := by
  obtain ⟨y,hy⟩ := (show (x : G) ∈ q.range from hx)
  exact ⟨⟨y.val,y.property,show q y ∈ H by rw [hy]; exact x.property⟩, Subtype.ext hy⟩

lemma iter (a z : C) (d : ℕ) :
    ((w a)^[d] z : V) = (w (a : V))^[d] z ∧ q ((w a)^[d] z) = (w (q a))^[d] (q z) := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    simp only [Function.iterate_succ_apply', w, Subgroup.coe_mul, Subgroup.coe_inv, map_mul,
      map_inv] at ih ⊢
    rw [ih.1, ih.2]
    exact ⟨rfl,rfl⟩

theorem depth (nC : C.Normal) {d : ℕ} (hd : Depth H d) :
    Depth (pull H C q) (d+1) := by
  intro y z
  let a := castIn H C q y
  have mem : w (y : V) z ∈ C := by
    unfold w
    rw [mul_assoc, mul_assoc, ← mul_assoc z]
    exact C.mul_mem a.property (nC.conj_mem _ (C.inv_mem a.property) z)
  let t : C := ⟨_,mem⟩
  obtain ⟨h1,h2⟩ := iter C q a t d
  rw [Function.iterate_succ_apply]
  change (w (a : V))^[d] t ∈ pull H C q
  rw [← h1]
  refine ⟨((w a)^[d] t).property,?_⟩
  change q ((w a)^[d] t) ∈ H
  rw [h2]
  exact hd (φ H C q y) (q t)

end Lift

end Cartesian
