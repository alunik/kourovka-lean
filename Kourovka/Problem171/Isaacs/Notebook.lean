import Isaacs.Partition
import Mathlib.FieldTheory.Finite.GaloisField

/-! The size and noncommutativity checks, followed by the concrete finite field witness. -/
noncomputable section
set_option autoImplicit false
namespace Isaacs

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable (L : K →ₗ[F] F)

theorem card_part (hc : Nat.card K = Nat.card F ^ 3)
    {H : Subgroup (V K)} (hp : H ∈ parts L) : Nat.card H = Nat.card K := by
  rcases hp with ⟨g,hg,rfl⟩ | ⟨h,c,hh,rfl⟩ | ⟨s,hs,rfl⟩
  · have hn : g ≠ 1 := by
      intro e
      exact hg ⟨0,0,by simp [e]⟩
    exact Nat.card_range_of_injective (scale_inj hn)
  · exact Nat.card_range_of_injective
      (show Function.Injective (fun a : K => tensor h (track L c a)) from
        (tensor_right hh).comp (track_inj L c))
  · calc
      Nat.card (row L s) = Nat.card (D F) :=
        Nat.card_range_of_injective (tensor_left (F := F) (vertical_ne L hs))
      _ = Nat.card K := by simp only [D,Nat.card_prod,hc]; ring

theorem row_nonabelian (he : L 1 = 1) (hne : (2 : F) ≠ -2) :
    ∃ H ∈ parts L, ∃ x ∈ H, ∃ y ∈ H, x * y ≠ y * x := by
  let h : D F := (1,0,0)
  let k : D F := (0,1,0)
  refine ⟨row L 1,Or.inr (Or.inr ⟨1,one_ne_zero,rfl⟩),
    tensor h (vertical L 1),(mem_row L).mpr ⟨h,rfl⟩,
    tensor k (vertical L 1),(mem_row L).mpr ⟨k,rfl⟩,?_⟩
  intro eq
  rw [row_mul,row_mul] at eq
  have hh := tensor_left (F := F) (vertical_ne L one_ne_zero) eq
  apply hne
  simpa [h,k,he] using congrArg (fun a : D F => a.2.2) hh

/-- For a cubic extension the construction gives a partition into groups of order
    |F|³. The ambient order is |F|¹⁸. -/
theorem cubic [Finite K] (hc : Nat.card K = Nat.card F ^ 3)
    (hne : (2 : F) ≠ -2) (he : L 1 = 1) :
    Nat.card (V K) = Nat.card F ^ 18 ∧
    (∀ H ∈ parts L, H ≠ ⊥ ∧ H ≠ ⊤ ∧ Nat.card H = Nat.card F ^ 3) ∧
    (∀ x : V K, x ≠ 1 → ∃! H : Subgroup (V K), H ∈ parts L ∧ x ∈ H) ∧
    (∃ H ∈ parts L, ∃ x ∈ H, ∃ y ∈ H, x * y ≠ y * x) := by
  refine ⟨by rw [size_V,hc,← pow_mul],?_,unique_part L,row_nonabelian L he hne⟩
  intro H hH
  have hh := card_part L hc hH
  have hK : 1 < Nat.card K := Finite.one_lt_card
  refine ⟨?_,?_,hh.trans hc⟩
  · rintro rfl
    rw [Subgroup.card_bot] at hh
    exact hK.ne hh
  · rintro rfl
    rw [Subgroup.card_top,size_V] at hh
    have hlt : Nat.card K ^ 1 < Nat.card K ^ 6 := Nat.pow_lt_pow_right hK (by decide)
    rw [pow_one] at hlt
    exact hlt.ne hh.symm

end Isaacs

open Isaacs

theorem Isaacs.notebook_17_1 :
    ∃ (G : Type) (_grp : Group G) (_fin : Finite G) (P : Set (Subgroup G)),
      (∀ H ∈ P, H ≠ ⊥ ∧ H ≠ ⊤) ∧
      (∀ x : G, x ≠ 1 → ∃! H : Subgroup G, H ∈ P ∧ x ∈ H) ∧
      (∀ H ∈ P, ∀ K ∈ P, Nat.card H = Nat.card K) ∧
      (∃ H ∈ P, ∃ x ∈ H, ∃ y ∈ H, x * y ≠ y * x) := by
  let K := GaloisField 3 3
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one (ZMod 3) (one_ne_zero : (1 : K) ≠ 0)
  have hc : Nat.card K = Nat.card (ZMod 3) ^ 3 := by
    rw [Nat.card_zmod]
    exact GaloisField.card 3 3 (by decide)
  obtain ⟨_,hs,hu,hn⟩ := cubic L hc (by decide) hL
  exact ⟨V K,inferInstance,inferInstance,parts L,
    fun H hH => ⟨(hs H hH).1,(hs H hH).2.1⟩,hu,
    fun H hH J hJ => (hs H hH).2.2.trans (hs J hJ).2.2.symm,hn⟩
