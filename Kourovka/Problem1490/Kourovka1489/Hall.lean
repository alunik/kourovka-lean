import Kourovka1489.Runs
import Kourovka1489.HallCongruence
import Kourovka1489.HallSubgroups
import Kourovka1489.PowerOrbits
import Kourovka1489.IndexPrime

/-! # Hall's abundance formula for all finite p-groups

Use the fixed classes of a normal subgroup of index p for the residue,
and the quotient by a central subgroup of order p for nonnegativity.
Both induction calls take place at the same universe level as G.
-/
namespace Kourovka1489
universe u

theorem hall_law : HallLaw.{u} := by
  intro p hp
  suffices main : ∀ m : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p^m →
      ∃ a, Nat.card (ConjClasses G) = Hall.count p m a by
    intro G _ _ m
    exact main m G
  intro m
  induction m with
  | zero =>
    intro G _ _ hm
    refine ⟨0, ?_⟩
    have h : Nat.card (ConjClasses G) ≤ Nat.card G :=
      Nat.card_le_card_of_surjective ConjClasses.mk ConjClasses.mk_surjective
    have hpos := Nat.card_pos (α := ConjClasses G)
    simp only [pow_zero] at hm
    rw [show Nat.card (ConjClasses G) = 1 by omega]
    simp [Hall.count, HallCount]
  | succ m ih =>
    intro G _ _ hm
    obtain ⟨H, hnormal, hindex, hH⟩ := HallSubgroups.exists_normal_index hp hm
    obtain ⟨b, hb⟩ := ih H hH
    have hs := card_classes_modEq_one_of_pow hp (IsPGroup.of_card hH) (indexPrimeStable H)
      (indexPrimeStable_one H) (fun x hx n _ => indexPrimeStable_pow H x hx n)
    have hres := Hall.modEq_succ (m := m) hp (indexPrime_class_count H hp hindex) hs
      (by rw [hb]; exact Hall.count_modEq _ _ _)
    apply Hall.exists_count_succ_of_add_le hp hres
    obtain ⟨C, hn, -, -, hC, hbound⟩ := HallSubgroups.exists_central_quotient hp hm
    obtain ⟨b', hb'⟩ := ih (G ⧸ C) hC
    rw [hb', Hall.count_eq_add_period p m b'] at hbound
    omega

theorem exists_profile (G : Type u) [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) : ∃ f, Profile G p f :=
  profile_exists G hall_law hp hG

/-- The two residual inputs of this reduction are explicit. -/
theorem uniform_of_order_and_doubles (order : PolynomialOrder.{u})
    (hd : BoundedFreeDoubles.{u}) : UniformCoclass.{u} :=
  uniform_of_free_doubles hall_law order hd

end Kourovka1489
