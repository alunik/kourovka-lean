import Mathlib

/-! Maximal kernels of two-sided total preorders. -/

namespace K1618.MaxQuot

open Filter

variable {G : Type*} [Group G]

/-- A total bi-invariant preorder, with its equivalence relation specified. -/
structure Compatible (N : Subgroup G) (R : G → G → Prop) : Prop where
  total : ∀ a b, R a b ∨ R b a
  trans : ∀ a b c, R a b → R b c → R a c
  left : ∀ g a b, R a b → R (g * a) (g * b)
  right : ∀ g a b, R a b → R (a * g) (b * g)
  eqv : ∀ a b, (R a b ∧ R b a) ↔ a⁻¹ * b ∈ N

def Admissible (N : Subgroup G) : Prop :=
  N.Normal ∧ ∃ R, Compatible N R

theorem admissible_bot [LinearOrder G] [MulLeftMono G] [MulRightMono G] :
    Admissible (⊥ : Subgroup G) := by
  refine ⟨inferInstance, (· ≤ ·), le_total, fun _ _ _ => le_trans,
    fun g _ _ h => mul_le_mul_right h g, fun g _ _ h => mul_le_mul_left h g, ?_⟩
  intro a b
  rw [Subgroup.mem_bot, inv_mul_eq_one]
  exact le_antisymm_iff.symm

/-- The ultrafilter is taken on the chain with its inclusion order. -/
theorem admissible_sSup {C : Set (Subgroup G)} (hc : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (had : ∀ N ∈ C, Admissible N) : Admissible (sSup C) := by
  classical
  have hmem := @Subgroup.mem_sSup_of_directedOn G _ C hne hc.directedOn
  constructor
  · constructor
    intro a ha g
    obtain ⟨N, hN, haN⟩ := (hmem).mp ha
    have : N.Normal := (had N hN).1
    exact le_sSup hN (Subgroup.Normal.conj_mem a haN g)
  let : Nonempty C := hne.to_subtype
  let : IsDirectedOrder C := ⟨hc.directedOn.directed_val⟩
  let U := Ultrafilter.of (atTop : Filter C)
  choose R hR using fun i : C => (had i.val i.property).2
  refine ⟨fun a b => ∀ᶠ i in (U : Filter C), R i a b, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact Ultrafilter.eventually_or.mp (Eventually.of_forall fun i => (hR i).total a b)
  · intro a b c hab hbc
    exact (hab.and hbc).mono fun i hi => (hR i).trans a b c hi.1 hi.2
  · intro g a b hab
    exact hab.mono fun i hi => (hR i).left g a b hi
  · intro g a b hab
    exact hab.mono fun i hi => (hR i).right g a b hi
  · intro a b
    constructor
    · rintro ⟨hab,hba⟩
      obtain ⟨i,hi⟩ := (hab.and hba).exists
      exact le_sSup i.property (((hR i).eqv a b).mp hi)
    · intro hab
      obtain ⟨N, hN, haN⟩ := (hmem).mp hab
      have htail : ∀ᶠ i in (U : Filter C), (⟨N,hN⟩ : C) ≤ i :=
        (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
      have hend := htail.mono fun i hi => ((hR i).eqv a b).mpr (hi haN)
      exact ⟨hend.mono fun _ h => h.1, hend.mono fun _ h => h.2⟩

theorem maximal_kernel [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (w : G) (hw : w ≠ 1) :
    ∃ N : Subgroup G, Admissible N ∧ w ∉ N ∧
      ∀ L, Admissible L → N ≤ L → w ∉ L → L ≤ N := by
  let S : Set (Subgroup G) := {N | Admissible N ∧ w ∉ N}
  have hbot : (⊥ : Subgroup G) ∈ S := ⟨admissible_bot, by simpa using hw⟩
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ L ∈ S, ∀ N ∈ C, N ≤ L := by
    intro C hsub hc y hy
    have hne : C.Nonempty := ⟨y,hy⟩
    refine ⟨sSup C, ⟨admissible_sSup hc hne (fun _ hn => (hsub hn).1), ?_⟩,
      fun _ hn => le_sSup hn⟩
    intro hwC
    obtain ⟨N,hN,hwN⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mp hwC
    exact (hsub hN).2 hwN
  obtain ⟨N, -, hN, hmax⟩ := zorn_le_nonempty₀ S hchain ⊥ hbot
  exact ⟨N, hN.1, hN.2, fun L hL hNL hwL => hmax ⟨hL,hwL⟩ hNL⟩

end K1618.MaxQuot
