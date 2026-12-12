import K2148.AxisConvex
import Mathlib.Data.Int.Interval

/-!
# Geometry of cyclic commensurators

Every infinite-order element in a proper thin Cayley metric has a
quasiconvex almost malnormal commensurator in which its cyclic subgroup
has finite index. Only the finite-set version of the index is needed.
-/

namespace K2148.Cay

variable {G : Type} [Group G]
namespace AxisMetric

def Covers (a : G) (H : Subgroup G) : Prop :=
  ∃ S : Set G, S.Finite ∧ ∀ g ∈ H, ∃ i : ℤ, ∃ s ∈ S, g = a^i * s

theorem Line.covers {X : Cay G} {D L : ℕ} {t x : G}
    (h : Line X D L (fun i : ℤ => t^i*x)) (hp : X.Proper) (ht : X.Thin D) :
    Covers t (CommAxis t) := by
  refine ⟨_,hp 1 (L + 9*err D + 2*X.d 1 x),fun g hg => ?_⟩
  obtain ⟨i,hi⟩ := h.bounded ht g hg
  refine ⟨i,(t^i)⁻¹*g,?_,by rw [mul_inv_cancel_left]⟩
  change X.d 1 _ ≤ _
  rw [← X.left (t^i) 1 _, mul_one, mul_inv_cancel_left]
  exact hi

namespace Covers
variable {a t : G} {H : Subgroup G}

theorem overlap (hc : Covers t H) (ha : a ∈ H) :
    ∃ m n : ℤ, m ≠ 0 ∧ a^m = t^n := by
  obtain ⟨S,hS,h⟩ := hc
  have : Finite S := hS.to_subtype
  have hrep (i : ℤ) : ∃ k : ℤ, ∃ s : S, a^i = t^k * s.val := by
    obtain ⟨k,s,hs,he⟩ := h _ (H.zpow_mem ha i)
    exact ⟨k,⟨s,hs⟩,he⟩
  choose k s hs using hrep
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite s
  exact ⟨i-j,k i-k j,sub_ne_zero.mpr hij,by
    rw [zpow_sub,zpow_sub,hs i,hs j,he]
    group⟩

theorem change_generator (hc : Covers t H) {m n : ℤ} (hn : n ≠ 0) (he : a^m = t^n) :
    Covers a H := by
  obtain ⟨S,hS,h⟩ := hc
  let f : ℤ × G → G := fun p => t^p.1 * p.2
  refine ⟨_,((Set.finite_Ico 0 |n|).prod hS).image f,fun g hg => ?_⟩
  obtain ⟨i,s,hs,rfl⟩ := h g hg
  have hr : i % n ∈ Set.Ico 0 |n| := ⟨Int.emod_nonneg _ hn, Int.emod_lt_abs _ hn⟩
  refine ⟨m*(i/n),f (i%n,s),⟨(i%n,s),⟨hr,hs⟩,rfl⟩,?_⟩
  change t^i * s = a^(m*(i/n)) * (t^(i%n)*s)
  rw [zpow_mul, he, ← zpow_mul, ← mul_assoc, ← zpow_add, add_comm, Int.emod_add_mul_ediv]

theorem almost_malnormal (hc : Covers a (CommAxis a)) (g : G) (hg : g ∉ CommAxis a) :
    Set.Finite {h : G | h ∈ CommAxis a ∧ g⁻¹*h*g ∈ CommAxis a} := by
  obtain ⟨S,hS,h⟩ := hc
  have : Finite S := hS.to_subtype
  let T := {h : G | h ∈ CommAxis a ∧ g⁻¹*h*g ∈ CommAxis a}
  have hrep (x : T) : ∃ i j : ℤ, ∃ s r : S,
      x.val = a^i * s.val ∧ g⁻¹*x.val*g = a^j * r.val := by
    obtain ⟨i,s,hs,he⟩ := h _ x.property.1
    obtain ⟨j,r,hr,hf⟩ := h _ x.property.2
    exact ⟨i,j,⟨s,hs⟩,⟨r,hr⟩,he,hf⟩
  choose i j s r h₁ h₂ using hrep
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun x : T => (s x,r x))
  intro x y he
  have hs : s x = s y := congrArg Prod.fst he
  have hr : r x = r y := congrArg Prod.snd he
  have hxy : a^(i x - i y) = x.val*y.val⁻¹ := by
    rw [zpow_sub, h₁ x, h₁ y, hs]
    group
  have hxg : g * a^(j x - j y) * g⁻¹ = x.val*y.val⁻¹ := by
    have hj : a^(j x - j y) = (g⁻¹*x.val*g) * (g⁻¹*y.val*g)⁻¹ := by
      rw [zpow_sub,h₂ x,h₂ y,hr]
      group
    rw [hj]
    group
  by_contra hne
  have hi : i x - i y ≠ 0 := by
    intro h0
    rw [h0,zpow_zero] at hxy
    exact hne (Subtype.ext (mul_inv_eq_one.mp hxy.symm))
  have hj : j x - j y ≠ 0 := by
    intro h0
    rw [h0,zpow_zero,mul_one,mul_inv_cancel] at hxg
    exact hne (Subtype.ext (mul_inv_eq_one.mp hxg.symm))
  exact hg (mem_CommAxis.mpr ⟨_,_,hj,hi,hxg.trans hxy.symm⟩)

end Covers
end AxisMetric

open AxisMetric

theorem axis (X : Cay G) {D : ℕ} (hp : X.Proper) (ht : X.Thin D) (a : G)
    (ha : ∀ i : ℤ, a^i = 1 → i = 0) :
    (∃ R : ℕ, X.Convex (CommAxis a) R) ∧
    (∀ g : G, g ∉ CommAxis a → Set.Finite {h : G | h ∈ CommAxis a ∧ g⁻¹*h*g ∈ CommAxis a}) ∧
    (∃ S : Set G, S.Finite ∧ ∀ g ∈ CommAxis a, ∃ i : ℤ, ∃ s ∈ S, g = a^i*s) := by
  obtain ⟨t,x,L,hat,h⟩ := regular hp ht ha
  have hc := h.covers hp ht
  obtain ⟨m,n,hm,he⟩ := hc.overlap (mem_CommAxis_of_commute hat)
  have hn : n ≠ 0 := by
    intro h0
    rw [h0,zpow_zero] at he
    exact hm (ha m he)
  have hH : CommAxis a = CommAxis t := by
    rw [← CommAxis_zpow a hm, he, CommAxis_zpow t hn]
  have hc' : Covers a (CommAxis a) := hH.symm ▸ hc.change_generator hn he
  refine ⟨?_,hc'.almost_malnormal,hc'⟩
  rw [hH]
  exact h.convex ht

end K2148.Cay
