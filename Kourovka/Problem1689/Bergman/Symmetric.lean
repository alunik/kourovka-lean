import Mathlib.SetTheory.Cardinal.Free
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Choose

/-!
# Bounded lengths on infinite symmetric groups

The support factorization and simultaneous encoding are adapted from the
Nilradical Kourovka 21.16 project, Width/Support.lean, Width/Encode.lean
and Width/Sym.lean. Here the underlying set has arbitrary infinite cardinality.
A fixed family of shifts and one common conjugator encode a sequence supported
in a prescribed moiety.
-/

set_option autoImplicit false
noncomputable section
namespace Bergman

universe u

open Cardinal Equiv

namespace Symmetric

variable {X : Type u}

/-- A set as large as the ambient set. -/
private def Large (A : Set X) : Prop := #X ≤ #A

private theorem large_eq {A : Set X} (hA : Large A) : #A = #X :=
  le_antisymm (mk_le_of_injective (f := fun x : A => x.val) Subtype.val_injective) hA

private theorem large_mono {A B : Set X} (hA : Large A) (h : A ⊆ B) : Large B :=
  le_trans hA (mk_le_mk_of_subset h)

private theorem large_union [Infinite X] {A B : Set X} (h : Large (A ∪ B)) :
    Large A ∨ Large B := by
  by_cases ha : Large A
  · exact Or.inl ha
  right
  by_contra hb
  exact (not_lt_of_ge h) ((mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt (aleph0_le_mk X) (lt_of_not_ge ha) (lt_of_not_ge hb)))

private theorem split_large [Infinite X] {S : Set X} (hs : Large S) :
    ∃ A B : Set X, Large A ∧ Large B ∧ A ⊆ S ∧ B ⊆ S ∧
      ∀ x, x ∈ A → x ∈ B → False := by
  obtain ⟨e⟩ : Nonempty ((X ⊕ X) ≃ S) := Cardinal.eq.mp (by rw [large_eq hs]; simp)
  let f (x : X) := (e (.inl x)).val
  let g (x : X) := (e (.inr x)).val
  refine ⟨Set.range f, Set.range g, ?_, ?_, ?_, ?_, ?_⟩
  · exact mk_le_of_injective (f := Set.rangeFactorization f) fun _ _ h =>
      Sum.inl.inj (e.injective (Subtype.ext (congrArg (fun z : Set.range f => z.val) h)))
  · exact mk_le_of_injective (f := Set.rangeFactorization g) fun _ _ h =>
      Sum.inr.inj (e.injective (Subtype.ext (congrArg (fun z : Set.range g => z.val) h)))
  · rintro _ ⟨x, rfl⟩
    exact (e (.inl x)).property
  · rintro _ ⟨x, rfl⟩
    exact (e (.inr x)).property
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have he : (Sum.inr y : X ⊕ X) = Sum.inl x := e.injective (Subtype.ext hy)
    cases he

private def Supported (U : Set X) (p : Perm X) : Prop := ∀ x ∉ U, p x = x

/-- Extend a partial bijection inside U, acting identically off U. -/
private theorem extend_inside {A D U : Set X} (ha : A ⊆ U) (hd : D ⊆ U)
    (ha' : Large (U \ A)) (hd' : Large (U \ D)) (e : A ≃ D) :
    ∃ r : Perm X, Supported U r ∧ ∀ x : A, r x = (e x : X) := by
  classical
  obtain ⟨f⟩ : Nonempty (↥(U \ A) ≃ ↥(U \ D)) :=
    Cardinal.eq.mp ((large_eq ha').trans (large_eq hd').symm)
  let w : Perm U := (Equiv.Set.sumDiffSubset ha).symm.trans
    ((Equiv.sumCongr e f).trans (Equiv.Set.sumDiffSubset hd))
  refine ⟨Perm.subtypeCongr (p := fun x => x ∈ U) w (Equiv.refl _), ?_, ?_⟩
  · intro x hx
    rw [Perm.subtypeCongr.right_apply _ _ hx]
    rfl
  · intro x
    rw [Perm.subtypeCongr.left_apply _ _ (ha x.property)]
    simp only [w, Equiv.trans_apply,
      Equiv.Set.sumDiffSubset_symm_apply_of_mem ha (x := ⟨x, ha x.property⟩) x.property]
    rfl

/-- Match p on a full-sized part of A using two permutations supported in U. -/
private theorem local_factor [Infinite X] {A U : Set X} (hA : Large A) (ha : A ⊆ U)
    (hc : Large (U \ A)) (p : Perm X) (hp : Large (A ∩ p ⁻¹' U)) :
    ∃ q v r : Perm X, Supported U q ∧ Supported Aᶜ v ∧ Supported U r ∧
      p = q * v * r⁻¹ := by
  classical
  obtain ⟨D, E, hD, hE, hd, he, hde⟩ := split_large hp
  have hdU : D ⊆ U := fun _ h => ha (hd h).1
  have hpd : p '' D ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hd hx).2
  have hd' : Large (U \ D) :=
    large_mono hc fun _ h => ⟨h.1, fun h' => h.2 (hd h').1⟩
  have hpe : Large (p '' E) := le_trans hE (mk_congr (p.image E)).le
  have hpd' : Large (U \ p '' D) := by
    apply large_mono hpe
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(he hx).2, ?_⟩
    rintro ⟨y, hy, hyx⟩
    exact hde x (p.injective hyx ▸ hy) hx
  obtain ⟨e⟩ : Nonempty (A ≃ D) := Cardinal.eq.mp ((large_eq hA).trans (large_eq hD).symm)
  obtain ⟨r, hr, hr'⟩ := extend_inside ha hdU hc hd' e
  obtain ⟨q, hq, hq'⟩ := extend_inside ha hpd hc hpd' (e.trans (p.image D))
  refine ⟨q, q⁻¹ * (p * r), r, hq, ?_, hr, by rw [mul_inv_cancel_left, mul_inv_cancel_right]⟩
  intro x hx
  have h : x ∈ A := by simpa using hx
  have hqr : q x = p (r x) := by
    have hrx : r x = (e ⟨x, h⟩ : X) := hr' ⟨x, h⟩
    rw [hrx]
    exact hq' ⟨x, h⟩
  rw [Perm.mul_apply, Perm.mul_apply, ← hqr]
  exact q.symm_apply_apply x

private abbrev Γ := FreeGroup ℕ

/-- If the generators move colours by left multiplication, so does every word. -/
private theorem lift_colour (c : X → Γ) (s : ℕ → Perm X)
    (hs : ∀ n x, c (s n x) = FreeGroup.of n * c x) (w : Γ) (x : X) :
    c (FreeGroup.lift s w x) = w * c x := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of n => simpa only [FreeGroup.lift_apply_of] using hs n x
  | inv_of n ih =>
    rw [map_inv]
    have h := ih ((FreeGroup.lift s (FreeGroup.of n))⁻¹ x)
    rw [Perm.coe_inv, Equiv.apply_symm_apply] at h
    exact (inv_mul_cancel_left _ _).symm.trans (congrArg (fun z => (FreeGroup.of n)⁻¹ * z) h.symm)
  | mul a b ha hb =>
    rw [map_mul, Perm.mul_apply, ha, hb, mul_assoc]

private def twist (c : X → Γ) (s t : ℕ → Perm X) (x : X) : X :=
  (FreeGroup.lift t (c x) * (FreeGroup.lift s (c x))⁻¹) x

private theorem twist_inv (c : X → Γ) (s t : ℕ → Perm X)
    (hs : ∀ n x, c (s n x) = FreeGroup.of n * c x)
    (ht : ∀ n x, c (t n x) = FreeGroup.of n * c x)
    (x : X) : twist c t s (twist c s t x) = x := by
  have hc : c (twist c s t x) = c x := by
    rw [twist, Perm.mul_apply, ← map_inv, lift_colour c t ht, lift_colour c s hs,
      mul_inv_cancel_left]
  rw [twist, hc]
  simp only [twist, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Compare the two actions using the identity map on the fibre of colour one. -/
private theorem encode (c : X → Γ) (s t : ℕ → Perm X)
    (hs : ∀ n x, c (s n x) = FreeGroup.of n * c x)
    (ht : ∀ n x, c (t n x) = FreeGroup.of n * c x) :
    ∃ u : Perm X, ∀ n, u * s n * u⁻¹ = t n := by
  let u : Perm X :=
    ⟨twist c s t, twist c t s, twist_inv c s t hs ht, twist_inv c t s ht hs⟩
  refine ⟨u, ?_⟩
  intro n
  apply (mul_inv_eq_iff_eq_mul).2
  apply Equiv.ext
  intro x
  change twist c s t (s n x) = t n (twist c s t x)
  unfold twist
  rw [hs n x, map_mul, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    mul_inv_rev]
  simp only [Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]

private theorem support_shifts [Infinite X] (U : Set X) (hu : Large U) (hu' : Large Uᶜ) :
    ∃ (c : X → Γ) (s : ℕ → Perm X), (∀ x ∈ U, c x = 1) ∧
      ∀ n x, c (s n x) = FreeGroup.of n * c x := by
  classical
  let V : Set (Γ × X) := {x | x.1 = 1}
  have hprod : #(Γ × X) ≤ #X := by
    simp only [Γ, mk_prod, mk_freeGroup, mk_nat, max_self, lift_uzero, lift_aleph0]
    exact mul_le_of_le (aleph0_le_mk X) (aleph0_le_mk X) le_rfl
  have hv : Large V :=
    hprod.trans (mk_le_of_injective (f := fun x : X => (⟨(1,x), rfl⟩ : V))
      fun _ _ h => congrArg (fun z : V => z.val.2) h)
  obtain ⟨w, hw⟩ := exists_ne (1 : Γ)
  have hv' : Large Vᶜ :=
    hprod.trans (mk_le_of_injective (f := fun x : X => (⟨(w,x), hw⟩ : ↥(Vᶜ)))
      fun _ _ h => congrArg (fun z : ↥(Vᶜ) => z.val.2) h)
  have hprod' : #X = #(Γ × X) :=
    le_antisymm (mk_le_of_injective (f := fun x : X => ((1 : Γ), x))
      fun _ _ h => congrArg Prod.snd h) hprod
  obtain ⟨f⟩ : Nonempty (U ≃ V) :=
    Cardinal.eq.mp ((large_eq hu).trans (hprod'.trans (large_eq hv).symm))
  obtain ⟨g⟩ : Nonempty (↥(Uᶜ) ≃ ↥(Vᶜ)) :=
    Cardinal.eq.mp ((large_eq hu').trans (hprod'.trans (large_eq hv').symm))
  let e := (Equiv.Set.compl f).symm g
  let s (n : ℕ) : Perm X :=
    (e.val.trans (Equiv.prodCongr (Equiv.mulLeft (FreeGroup.of n)) (Equiv.refl X))).trans e.val.symm
  refine ⟨fun x => (e.val x).1, s, ?_, ?_⟩
  · intro x hx
    have he : e.val x = (f ⟨x, hx⟩).val := e.property ⟨x, hx⟩
    change (e.val x).1 = 1
    rw [he]
    exact (f ⟨x, hx⟩).property
  · intro n x
    simp only [s, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl

private theorem support_colour {U : Set X} {c : X → Γ} (hc : ∀ x ∈ U, c x = 1)
    (p : Perm X) (hp : Supported U p) (x : X) : c (p x) = c x := by
  by_cases hx : x ∈ U
  · have hy : p x ∈ U := by
      by_contra hy
      have h : p x = x := p.injective (hp (p x) hy)
      exact hy (h.symm ▸ hx)
    rw [hc _ hy, hc _ hx]
  · rw [hp x hx]

/-- A single common conjugator rules out a sequence of permutations with
lengths growing faster than the lengths of the prescribed shifts. -/
private theorem bound_support [Infinite X] (L : Perm X → ℕ)
    (hi : ∀ p, L p⁻¹ = L p) (hm : ∀ p q, L (p * q) ≤ L p + L q)
    (U : Set X) (hu : Large U) (hu' : Large Uᶜ) :
    ∃ b, ∀ p : Perm X, Supported U p → L p ≤ b := by
  obtain ⟨c, s, hc, hs⟩ := support_shifts U hu hu'
  by_contra h
  have hk (n : ℕ) : ∃ p : Perm X, Supported U p ∧ 2 * L (s n) + n < L p := by
    by_contra hn
    exact h ⟨2 * L (s n) + n, fun p hp => le_of_not_gt fun hgt => hn ⟨p, hp, hgt⟩⟩
  choose k hsup hlarge using hk
  have ht (n : ℕ) (x : X) : c ((k n * s n) x) = FreeGroup.of n * c x := by
    rw [Perm.mul_apply, support_colour hc _ (hsup n), hs]
  obtain ⟨u, huconj⟩ := encode c s (fun n => k n * s n) hs ht
  have he (n : ℕ) : k n = u * s n * u⁻¹ * (s n)⁻¹ := by
    rw [huconj n, mul_inv_cancel_right]
  have hb (n : ℕ) : L (k n) ≤ 2 * L (s n) + 2 * L u := by
    rw [he]
    have h1 := hm (u * s n * u⁻¹) (s n)⁻¹
    have h2 := hm (u * s n) u⁻¹
    have h3 := hm u (s n)
    rw [hi] at h1 h2
    omega
  exact (not_lt_of_ge (hb (2 * L u))) (hlarge _)

end Symmetric

open Bergman.Symmetric

/-- Every symmetric subadditive natural-valued length on the full symmetric
group of an infinite set is bounded. -/
theorem sym_bound {X : Type u} [Infinite X] (L : Equiv.Perm X → ℕ)
    (hi : ∀ p, L p⁻¹ = L p) (hm : ∀ p q, L (p * q) ≤ L p + L q) :
    ∃ b : ℕ, ∀ p, L p ≤ b := by
  obtain ⟨A, R, hA, hR, _, _, hAR⟩ :=
    split_large (X := X) (S := Set.univ) (by unfold Large; rw [mk_univ])
  obtain ⟨B, C, hB, hC, hb, hc, hBC⟩ := split_large hR
  have haB : A ⊆ Bᶜ := fun x h h' => hAR x h (hb h')
  have haC : A ⊆ Cᶜ := fun x h h' => hAR x h (hc h')
  have hbA : Large (Bᶜ \ A) :=
    large_mono hC fun x h => ⟨fun h' => hBC x h' h, fun h' => hAR x h' (hc h)⟩
  have hcA : Large (Cᶜ \ A) :=
    large_mono hB fun x h => ⟨hBC x h, fun h' => hAR x h' (hb h)⟩
  have ha' : Large Aᶜ := large_mono hR fun x h h' => hAR x h' h
  obtain ⟨a, hla⟩ := bound_support L hi hm Aᶜ ha' (by simpa using hA)
  obtain ⟨b, hlb⟩ := bound_support L hi hm Bᶜ (large_mono hA haB) (by simpa using hB)
  obtain ⟨d, hld⟩ := bound_support L hi hm Cᶜ (large_mono hA haC) (by simpa using hC)
  refine ⟨max b d + a + max b d, ?_⟩
  intro p
  have hcover : A ⊆ (A ∩ p ⁻¹' Bᶜ) ∪ (A ∩ p ⁻¹' Cᶜ) := by
    intro x hx
    by_cases h : p x ∈ B
    · exact Or.inr ⟨hx, hBC (p x) h⟩
    · exact Or.inl ⟨hx, h⟩
  have estimate (U : Set X) (ha : A ⊆ U) (hf : Large (U \ A))
      (hp : Large (A ∩ p ⁻¹' U)) (hu : ∀ r, Supported U r → L r ≤ max b d) :
      L p ≤ max b d + a + max b d := by
    obtain ⟨q, v, r, hq, hv, hr, he⟩ := local_factor hA ha hf p hp
    rw [he]
    refine (hm _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (hm _ _).trans (Nat.add_le_add (hu _ hq) (hla _ hv))
    · rw [hi]
      exact hu _ hr
  rcases large_union (large_mono hA hcover) with h | h
  · exact estimate Bᶜ haB hbA h fun r hr => (hlb r hr).trans (le_max_left _ _)
  · exact estimate Cᶜ haC hcA h fun r hr => (hld r hr).trans (le_max_right _ _)

end Bergman
