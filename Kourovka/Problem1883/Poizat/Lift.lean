import Poizat.Batch
import Poizat.Project
import Poizat.Labels

namespace Poizat
open Filter Set
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] {F : Set G} {T : Tests G} {k m : ℕ}

def Layer (F : Set G) (k : ℕ) (T : Tests G) : Prop :=
  Closed T k ∧ ∃ (N : ℕ) (Q : G → Blocks G),
    (∀ g, Ready F N g (Q g)) ∧ ∀ g, Covers T k (Q g)

theorem start {p : Ultrafilter G} (hfree : ∀ s : Set G, s.Finite → sᶜ ∈ p) (F : Set G) :
    ∃ T, Layer F 0 T := by
  let T : Tests G := fun _ => {(pure ∅ : Ultrafilter (Finset G))}
  refine ⟨T, ⟨fun _ _ => Set.finite_singleton _, ?_, rfl, ?_⟩, 2,
    fun g => Ultrafilter.map (fun x => ({g,x} : Finset G)) p, ?_, fun _ => cov_zero rfl⟩
  · rintro r _ U hU
    obtain rfl : U = (pure ∅ : Ultrafilter (Finset G)) := hU
    exact Nat.zero_le r
  · intro a b _ U hu V hv
    have h : U = (pure ∅ : Ultrafilter (Finset G)) := hu
    rw [h, join_zero]
    exact hv
  · intro g D
    rw [Ultrafilter.coe_map, eventually_map]
    have h : ∀ᶠ x in (p : Filter G), x ∉ D := hfree _ D.finite_toSet
    filter_upwards [h] with x hx
    refine ⟨(Finset.card_insert_le _ _).trans (by simp), Subgroup.subset_closure (Or.inr (by simp)), ?_⟩
    exact fun H => hx (H (by simp))

/-- The next layer adds tests for subblocks lying in one child. A split
subblock is already controlled by products of lower-order tests. -/
theorem step {p : Ultrafilter G}
    (hw : ∀ A ∈ p, ball m (F ∪ A) = Set.univ)
    (h : Layer F k T) :
    ∃ T', Layer F (k+1) T' ∧ ∀ r ≤ k, T' r = T r := by
  obtain ⟨c, N, Q, hq, hc⟩ := h
  have hbound : ∀ᶠ t in (p.bind Q : Filter (Finset G)), t.card ≤ N :=
    show ∀ᶠ g in (p : Filter G), ∀ᶠ t in (Q g : Filter (Finset G)), t.card ≤ N from
      Eventually.of_forall fun g => (hq g ∅).mono fun _ ht => ht.1
  obtain ⟨L, hL, hb, hv⟩ := projects (p.bind Q) N (k+1) hbound
  let T' := extend T k L
  have c' : Closed T' (k+1) := extend_closed c hL hb
  have hc' (g : G) : Covers T' k (Q g) := by
    intro r hr P hP
    exact hc g r hr P (by rwa [show T' r = T r from ext_old _ hr] at hP)
  choose B hbc hbr hbt using batch c' Q hq hc'
  choose R hRA hRg using labels hw
  refine ⟨T', ⟨c', (m+1)*N, fun g => (R g).bind B, ?_, ?_⟩, fun _ hr => ext_old L hr⟩
  · intro g D
    change ∀ᶠ l in (R g : Filter (Finset G)), ∀ᶠ (s : Finset G) in (B l : Filter (Finset G)),
      s.card ≤ (m+1)*N ∧ g ∈ Subgroup.closure (F ∪ (↑s : Set G)) ∧ ¬s ⊆ D
    filter_upwards [hRg g] with l hl
    filter_upwards [hbr l D] with s hs
    refine ⟨hs.1.trans (Nat.mul_le_mul_right N hl.2.1), ?_, hs.2.2 hl.1⟩
    have hh : Subgroup.closure (F ∪ (↑l : Set G)) ≤ Subgroup.closure (F ∪ (↑s : Set G)) :=
      (Subgroup.closure_le _).mpr (Set.union_subset (fun _ hx => Subgroup.subset_closure (Or.inl hx)) hs.2.1)
    exact hh hl.2.2
  · intro g r hr P hp
    change ∀ᶠ l in (R g : Filter (Finset G)), ∀ᶠ s in (B l : Filter (Finset G)), checkSub r P s
    by_cases le : r ≤ k
    · exact Eventually.of_forall fun l => hbc l r le P hp
    have he : r = k+1 := by omega
    subst r
    let A : Set G := {y | ∀ᶠ t in (Q y : Filter (Finset G)), checkSub (k+1) P t}
    have hA : A ∈ p := hv P (fun U hU => hp U (ext_new L hU))
    obtain ⟨y,hy⟩ := Filter.nonempty_of_mem (show A ∈ (p : Filter G) from hA)
    obtain ⟨s,hs⟩ := (show ∀ᶠ t in (Q y : Filter (Finset G)), checkSub (k+1) P t from hy).exists
    have h0 : P ∅ := hs _ (Finset.empty_subset _) (Nat.zero_le _)
    filter_upwards [hRA g A hA] with l hl
    exact hbt l P hp h0 fun _ hx => hl hx

end
end Poizat
