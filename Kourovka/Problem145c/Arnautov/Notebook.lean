import Arnautov.Topology
import Arnautov.Cosets

/-!
# Kourovka Notebook 14.5(c), V. I. Arnautov

Mathlib orders topologies by reverse inclusion. The three-element chain is
therefore written c < b < a, and the infinite sequence is strictly antitone.
-/
noncomputable section
namespace Arnautov

theorem antiB : Antitone B := fun _ _ h => inf_le_inf_right _ (antiA h)
theorem antiH : Antitone H := fun _ _ h => inf_le_inf_right _ (antiB h)
theorem antiK (k : ℕ) : Antitone (K k) := fun _ _ h => inf_le_inf_right _ (antiA h)

private theorem central_of_le {U : ℕ → Subgroup G} (hu : ∀ n, U n ≤ A n) :
    ∀ g : G, ∃ n, ∀ h ∈ U n, Commute g h := by
  intro g
  obtain ⟨n, hn⟩ := centralA g
  exact ⟨n, fun h hh => hn h (hu n hh)⟩

private theorem centralB : ∀ g : G, ∃ n, ∀ h ∈ B n, Commute g h :=
  central_of_le (fun _ => inf_le_left)

private theorem centralH : ∀ g : G, ∃ n, ∀ h ∈ H n, Commute g h :=
  central_of_le (fun _ => le_trans inf_le_left inf_le_left)

private theorem centralK (k : ℕ) : ∀ g : G, ∃ n, ∀ h ∈ K k n, Commute g h :=
  central_of_le (fun _ => inf_le_left)

theorem kourovka_14_5c :
    ∃ (G : Type) (_ : Group G), Countable G ∧ Infinite G ∧
      ∃ a b c : TopologicalSpace G,
        @IsTopologicalGroup G a _ ∧ @T2Space G a ∧
        @IsTopologicalGroup G b _ ∧ @T2Space G b ∧
        @IsTopologicalGroup G c _ ∧ @T2Space G c ∧
        c < b ∧ b < a ∧
        (¬ ∃ t : TopologicalSpace G, @IsTopologicalGroup G t _ ∧ b < t ∧ t < a) ∧
        (¬ ∃ t : TopologicalSpace G, @IsTopologicalGroup G t _ ∧ c < t ∧ t < b) ∧
        ∃ s : ℕ → TopologicalSpace G, StrictAnti s ∧
          ∀ n, @IsTopologicalGroup G (s n) _ ∧ @T2Space G (s n) ∧ c < s n ∧ s n < a :=
by
  let a := tailTop A antiA centralA
  let b := tailTop B antiB centralB
  let c := tailTop H antiH centralH
  let s := fun k => tailTop (K k) (antiK k) (centralK k)
  refine ⟨G, inferInstance, inferInstance, inferInstance, a, b, c,
    tailTop_group A antiA centralA, tailTop_t2 A antiA centralA sepA,
    tailTop_group B antiB centralB,
    tailTop_t2 B antiB centralB (fun g hg => sepA g (fun n => (hg n).1)),
    tailTop_group H antiH centralH,
    tailTop_t2 H antiH centralH (fun g hg => sepA g (fun n => (hg n).1.1)),
    ?_, ?_, ?_, ?_, s, ?_, ?_⟩
  · apply tailTop_lt B antiB centralB H antiH centralH (fun _ => inf_le_left)
    refine ⟨0, fun m => ?_⟩
    obtain ⟨g, hg, hf⟩ := mover m
    exact ⟨g, hg, fun he => hf he.2⟩
  · apply tailTop_lt A antiA centralA B antiB centralB (fun _ => inf_le_left)
    exact ⟨0, fun m => ⟨tr m 1, tr_A _ _, fun he => tr_not_L m one_ne_zero he.2⟩⟩
  · rintro ⟨t, ht, hbt, hta⟩
    exact tailTop_no_between A antiA centralA B antiB centralB L
      (fun _ => rfl) first_cosets t ht ⟨hbt, hta⟩
  · rintro ⟨t, ht, hct, htb⟩
    exact tailTop_no_between B antiB centralB H antiH centralH F
      (fun _ => rfl) second_cosets t ht ⟨hct, htb⟩
  · apply strictAnti_nat_of_succ_lt
    intro k
    exact tailTop_lt (K k) (antiK k) (centralK k) (K (k + 1)) (antiK _) (centralK _)
      (K_step k) ⟨0, fun m => ⟨_, tr_K k m, tr_not_K_next k m⟩⟩
  · intro k
    refine ⟨tailTop_group (K k) (antiK k) (centralK k),
      tailTop_t2 (K k) (antiK k) (centralK k) (fun g hg => sepA g (fun n => (hg n).1)),
      ?_, ?_⟩
    · apply tailTop_lt (K k) (antiK k) (centralK k) H antiH centralH (H_le_K k)
      refine ⟨0, fun m => ⟨_, tr_K k m, fun he => ?_⟩⟩
      exact tr_not_L m (pow_ne_zero k two_ne_zero) he.1.2
    · apply tailTop_lt A antiA centralA (K k) (antiK k) (centralK k)
        (fun _ => inf_le_left)
      refine ⟨0, fun m => ?_⟩
      obtain ⟨g, hg, hf⟩ := mover m
      exact ⟨g, hg.1, fun he => no_shift (g := g) hg.2 hf k he.2⟩

end Arnautov
