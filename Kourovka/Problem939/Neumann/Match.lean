import Neumann.Global
import Neumann.Row
import Neumann.Repair
import Mathlib.Logic.Equiv.Prod

/-! Matching subsets with the same ideal memberships, including the exceptional rows. -/
namespace Neumann

open Set Filter

variable {Ω α : Type} (e : ℕ × ℕ ≃ Ω) (U : Ultrafilter ℕ) (f : α → ℕ → ℕ)

def rowPerm (p : ℕ → Equiv.Perm ℕ) : Equiv.Perm Ω :=
  e.symm.trans ((Equiv.prodCongrRight p).trans e)

theorem row_image (p : ℕ → Equiv.Perm ℕ) (A : Set Ω) (t : ℕ) :
    row e (rowPerm e p '' A) t = p t '' row e A t := by
  have heq (i j : ℕ) : rowPerm e p (e (i,j)) = e (i,p i j) := by
    simp [rowPerm]
  ext j
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨⟨r,k⟩,rfl⟩ := e.surjective x
    rw [heq] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.injective he)
    exact ⟨k, hx, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨e (t,k), hk, heq t k⟩

private theorem same_eventually {P Q : ℕ → Prop}
    (h : (∀ᶠ t in U, P t) ↔ ∀ᶠ t in U, Q t) : ∀ᶠ t in U, P t ↔ Q t := by
  have h₁ := Ultrafilter.eventually_imp.mpr h.mp
  have h₂ := Ultrafilter.eventually_imp.mpr h.mpr
  exact (h₁.and h₂).mono fun _ h' => ⟨h'.1, h'.2⟩

theorem match_rows (b : ℕ → ℕ) (hb : ∀ a t, f a t ≤ b t)
    (A B : Set Ω) (ha : ¬ negligible e U A) (hy : ¬ negligible e U B)
    (hac : ¬ negligible e U Aᶜ) (hyc : ¬ negligible e U Bᶜ)
    (h : ∀ a, test e U (f a) A ↔ test e U (f a) B)
    (hc : ∀ a, test e U (f a) Aᶜ ↔ test e U (f a) Bᶜ) :
    ∃ g : Equiv.Perm Ω, g ∈ stabilizers e U f ∧ negligible e U (((g '' A) \ B) ∪ (B \ (g '' A))) := by
  classical
  let good := fun t => (row e A t).Infinite ∧ (row e B t).Infinite ∧
    ((row e A t)ᶜ).Infinite ∧ ((row e B t)ᶜ).Infinite
  have large : ∀ᶠ t in U, good t :=
    (Ultrafilter.eventually_not.mpr ha).and ((Ultrafilter.eventually_not.mpr hy).and
      ((Ultrafilter.eventually_not.mpr hac).and (Ultrafilter.eventually_not.mpr hyc)))
  have choice (t : ℕ) : ∃ p : Equiv.Perm ℕ, good t →
      p '' row e A t = row e B t ∧
      ∀ j ≤ b t, (small j (row e A t) ↔ small j (row e B t)) →
        (small j ((row e A t)ᶜ) ↔ small j ((row e B t)ᶜ)) →
        ∀ Z : Set ℕ, small j (p '' Z) ↔ small j Z := by
    by_cases ht : good t
    · obtain ⟨p,hp⟩ := row_match (b t) _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
      exact ⟨p, fun _ => hp⟩
    · exact ⟨1, fun h' => (ht h').elim⟩
  choose p hp using choice
  refine ⟨rowPerm e p, (mem_stabilizers e U f _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro X
    apply eventually_congr
    apply Eventually.of_forall
    intro t
    rw [row_image, small_zero, small_zero]
    exact Set.finite_image_iff (p t).injective.injOn
  · intro a X
    apply eventually_congr
    have h₁ := same_eventually U (h a)
    have h₂ := same_eventually U (hc a)
    apply (large.and (h₁.and h₂)).mono
    rintro t ⟨ht, hA, hC⟩
    rw [row_image]
    exact (hp t ht).2 _ (hb a t) hA hC _
  · apply large.mono
    intro t ht
    have heq := (row_image e p A t).trans (hp t ht).1
    change small 0 ((row e (rowPerm e p '' A) t \ row e B t) ∪
      (row e B t \ row e (rowPerm e p '' A) t))
    rw [heq, sdiff_self, union_self]
    exact small_empty _

variable [Countable Ω]

theorem match_sets (hu : ∀ i : ℕ, ∀ᶠ t in U, t ≠ i)
    (b : ℕ → ℕ) (hb : ∀ a t, f a t ≤ b t)
    (A B : Set Ω) (fin : A.Finite ↔ B.Finite) (n : A.ncard = B.ncard)
    (finc : (Aᶜ).Finite ↔ (Bᶜ).Finite) (nc : (Aᶜ).ncard = (Bᶜ).ncard)
    (hJ : negligible e U A ↔ negligible e U B)
    (hJc : negligible e U Aᶜ ↔ negligible e U Bᶜ)
    (h : ∀ a, test e U (f a) A ↔ test e U (f a) B)
    (hc : ∀ a, test e U (f a) Aᶜ ↔ test e U (f a) Bᶜ) :
    ∃ g : Equiv.Perm Ω, g ∈ stabilizers e U f ∧ g '' A = B := by
  by_cases ha : A.Finite
  · obtain ⟨g, hg, hs⟩ := repair_finite A B ha (fin.mp ha) n
    exact ⟨g, supported e U f g (negligible_of_finite e U hs), hg⟩
  by_cases hac : (Aᶜ).Finite
  · obtain ⟨g, hg, hs⟩ := repair_finite Aᶜ Bᶜ hac (finc.mp hac) nc
    rw [Equiv.image_compl] at hg
    exact ⟨g, supported e U f g (negligible_of_finite e U hs), compl_injective hg⟩
  have hy : B.Infinite := mt fin.mpr ha
  have hyc : (Bᶜ).Infinite := mt finc.mpr hac
  have patch := repair (negligible e U) (fun _ _ => test_sub e U)
    (fun _ _ => test_union e U) (tall e U hu)
  by_cases hs : negligible e U A
  · have hd : negligible e U ((A \ B) ∪ (B \ A)) :=
      test_sub e U (union_subset_union sdiff_subset sdiff_subset) (test_union e U hs (hJ.mp hs))
    obtain ⟨g,hg,hsupp⟩ := patch A B ha hy hac hyc hd
    exact ⟨g, supported e U f g hsupp, hg⟩
  by_cases hsc : negligible e U Aᶜ
  · have hd : negligible e U ((Aᶜ \ Bᶜ) ∪ (Bᶜ \ Aᶜ)) :=
      test_sub e U (union_subset_union sdiff_subset sdiff_subset) (test_union e U hsc (hJc.mp hsc))
    obtain ⟨g,hg,hsupp⟩ := patch Aᶜ Bᶜ hac hyc (by rwa [compl_compl]) (by rwa [compl_compl]) hd
    rw [Equiv.image_compl] at hg
    exact ⟨g, supported e U f g hsupp, compl_injective hg⟩
  obtain ⟨p, hp, hd⟩ := match_rows e U f b hb A B hs (mt hJ.mpr hs) hsc (mt hJc.mpr hsc) h hc
  have ipa : (p '' A).Infinite := (Set.infinite_image_iff p.injective.injOn).mpr ha
  have ipc : (p '' A)ᶜ.Infinite := by
    rw [← Equiv.image_compl]
    exact (Set.infinite_image_iff p.injective.injOn).mpr hac
  obtain ⟨q, hq, hsupp⟩ := patch _ _ ipa hy ipc hyc hd
  refine ⟨q * p, (stabilizers e U f).mul_mem (supported e U f q hsupp) hp, ?_⟩
  change (fun x => q (p x)) '' A = B
  rwa [← image_image q p A]

end Neumann
