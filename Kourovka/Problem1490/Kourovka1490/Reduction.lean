import Kourovka1490.Statement
import Kourovka1489.Hall

namespace Kourovka1490
open Kourovka1489
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] [Finite G] {p : ℕ} {f : ℕ → ℕ}

theorem exact_of_fusion (hp : p.Prime) (hg : IsPGroup p G) {i : ℕ}
    (hi : i < Group.nilpotencyClass G)
    (he : Nat.card (ConjClasses («prefix» G (i+1))) =
      Nat.card (ConjClasses («prefix» G i)) + p ^ width G p i - 1) :
    ExactCenter G i := by
  intro x hx
  apply (mk_mem_layer_iff G i x).mp
  rw [← prefix_center_of_eq G hp hg he (width_pos G hp hg hi)]
  refine Subgroup.mem_center_iff.mpr ?_
  intro y
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (gamma G (i+1)) y
  rw [eq_comm, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (hx z)

theorem exact_or_odd (hp : p.Prime) (hg : IsPGroup p G) (hf : Profile G p f)
    {i : ℕ} (hi : i < Group.nilpotencyClass G) (he : f (i+1) = f i)
    (hn : ¬ ExactCenter G i) :
    width G p i = 1 ∧ level G p i % 2 = 1 := by
  have ha := width_pos G hp hg hi
  have hb := width_le_two G hp hg hf he
  have hn' : width G p i ≠ 2 := fun h => hn
    (exact_of_fusion hp hg hi (free_double G hp hf he h))
  have hw : width G p i = 1 := by omega
  have hn'' : level G p i % 2 ≠ 0 := fun h => hn
    (exact_of_fusion hp hg hi (free_odd G hp hf he hw h))
  exact ⟨hw, by omega⟩

theorem two_steps (hp : p.Prime) (hg : IsPGroup p G) (hf : Profile G p f)
    (i : ℕ) (hi : i+1 < Group.nilpotencyClass G)
    (ha : ¬ ExactCenter G i) (hb : ¬ ExactCenter G (i+1)) :
    f i < f (i+2) := by
  have h := profile_mono G hp hg hf
  have h₁ : f i ≤ f (i+1) := h (Nat.le_succ i)
  have h₂ : f (i+1) ≤ f (i+2) := h (Nat.le_succ (i+1))
  by_contra! he
  obtain ⟨hw,ho⟩ := exact_or_odd hp hg hf (i:=i) (by omega) (le_antisymm (h₂.trans he) h₁) ha
  have h' := (exact_or_odd hp hg hf hi (le_antisymm (he.trans h₁) h₂) hb).2
  rw [level_succ, hw] at h'
  omega

theorem exact_near (hp : p.Prime) (hg : IsPGroup p G) (hf : Profile G p f)
    (a b : ℕ) (ha : f (Group.nilpotencyClass G) = a)
    (hc : b+2*a+2 ≤ Group.nilpotencyClass G) :
    ∃ i, b ≤ i ∧ i < b+2*a+2 ∧ ExactCenter G i := by
  by_contra! no
  have lower (k : ℕ) (hk : k ≤ a+1) : k ≤ f (b+2*k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have ht : f (b+2*k) < f (b+2*k+2) := two_steps hp hg hf _ (by omega)
        (no _ (by omega) (by omega)) (no _ (by omega) (by omega))
      rw [show b+2*(k+1) = b+2*k+2 by omega]
      exact lt_of_le_of_lt (ih (by omega)) ht
  have hh := (lower (a+1) le_rfl).trans (profile_mono G hp hg hf
    (show b+2*(a+1) ≤ Group.nilpotencyClass G by omega))
  omega

/-- Uniform control only of indices with a nonzero graded left radical. -/
def BoundedRadicals : Prop :=
  ∀ a : ℕ, ∃ b : ℕ, ∀ p n e : ℕ, p.Prime → e ≤ 1 →
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p ^ (2*n + e) →
      Nat.card (ConjClasses G) = HallCount p n e a →
      ∀ d : ℕ, b ≤ d → d+1 < Group.nilpotencyClass G → Detect G d

theorem uniform_of_radicals (h : BoundedRadicals.{u}) : UniformCoincidence.{u} := by
  intro a
  obtain ⟨b, hb⟩ := h a
  refine ⟨b+2*a+3, by omega, ?_⟩
  intro p n e hp he H _ _ hm hk i hi hi'
  let : Fact p.Prime := ⟨hp⟩
  have hg : IsPGroup p H := IsPGroup.of_card hm
  let : Group.IsNilpotent H := hg.isNilpotent
  obtain ⟨g, hg'⟩ := profile_exists H hall_law hp hg
  have ha : g (Group.nilpotencyClass H) = a := profile_last H hp hm hg'
    (by rw [Hall.count_eq he]; exact hk)
  obtain ⟨s, hs, hs', hsz⟩ := exact_near hp hg hg' a b ha (by omega)
  exact coincidence_from hsz (fun d hd => hb p n e hp he H hm hk d (hs.trans hd))
    i (by omega) hi'

theorem radicals_of_uniform (h : UniformCoincidence.{u}) : BoundedRadicals.{u} := by
  intro a
  obtain ⟨t, _, ht⟩ := h a
  refine ⟨t, ?_⟩
  intro p n e hp he H _ _ hm hk d hd hc x _hx hxy
  have h₁ := ht p n e hp he H hm hk (d+2) (by omega) (by omega)
  have h₂ := ht p n e hp he H hm hk (d+3) (by omega) (by omega)
  change gamma H (d+1) = _ at h₁
  change gamma H (d+2) = _ at h₂
  rw [h₁, show Group.nilpotencyClass H + 1 - (d+2) =
    Group.nilpotencyClass H + 1 - (d+3) + 1 by omega,
    Subgroup.mem_upperCentralSeries_succ_iff, ← h₂]
  exact hxy

theorem exact_reduction : UniformCoincidence.{u} ↔ BoundedRadicals.{u} :=
  ⟨radicals_of_uniform, uniform_of_radicals⟩

end Kourovka1490
