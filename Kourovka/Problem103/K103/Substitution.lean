import K103.Semantics

/-!
Inclusion is witnessed by words without variables. The cutoff in the
fresh-variable argument can depend on a single equation, cf. Anashin §2.1.
-/
set_option autoImplicit false
noncomputable section
universe u
namespace K103

variable {G Y Z : Type u} [Group G] {B : Basis Y} {D : Basis Z}

/-- Finiteness of support, expressed without choosing a word representative. -/
theorem eventually_eq (a : ℕ → Word Y →* G) (b : Word Y →* G)
    (h : ∀ l, ∃ k, ∀ n : ℕ, k ≤ n → a n (FreeGroup.of l) = b (FreeGroup.of l))
    (w : Word Y) : ∃ k, ∀ n : ℕ, k ≤ n → a n w = b w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, fun n _ => by simp⟩
  | of l => exact h l
  | inv_of l ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, fun n hn => by rw [map_inv, map_inv, hk n hn]⟩
  | mul x y ihx ihy =>
    obtain ⟨i, hi⟩ := ihx
    obtain ⟨j, hj⟩ := ihy
    refine ⟨max i j, fun n hn => ?_⟩
    rw [map_mul, map_mul, hi n (le_trans (le_max_left _ _) hn),
      hj n (le_trans (le_max_right _ _) hn)]

def erase : Word Y →* FreeGroup Y := evaluate FreeGroup.of (fun _ => 1)

def lower (n i : ℕ) : Word Y := if i < n then 1 else varX (i - n)

theorem erase_eventually (p : Word Y) :
    ∃ k, ∀ n : ℕ, k ≤ n → evaluate coeff (lower n) p = embed (erase p) := by
  apply eventually_eq (fun n => evaluate coeff (lower n)) (embed.comp erase) _ p
  rintro (y | i)
  · exact ⟨0, fun n _ => by simp [embed, erase, evaluate, coeff]⟩
  · refine ⟨i+1, fun n hn => ?_⟩
    have hi : i < n := hn
    simp [erase, evaluate, lower, hi]

theorem fresh (p : Z → Word Y) (d : Word Z) :
    ∃ n : ℕ, evaluate coeff (lower n) (evaluate p (fun i => varX (n+i)) d) =
        evaluate (fun z => embed (erase (p z))) varX d := by
  have e := eventually_eq
    (fun n => (evaluate coeff (lower n)).comp (evaluate p (fun i => varX (n+i))))
    (evaluate (fun z => embed (erase (p z))) varX)
  have h : ∃ k, ∀ n : ℕ, k ≤ n →
      ((evaluate coeff (lower n)).comp (evaluate p (fun i => varX (n+i)))) d =
        evaluate (fun z => embed (erase (p z))) varX d := by
    apply e _ d
    rintro (z | i)
    · simpa only [MonoidHom.comp_apply, evaluate, FreeGroup.lift_apply_of, Sum.elim_inl]
        using erase_eventually (p z)
    · refine ⟨0, fun n _ => ?_⟩
      simp [evaluate, varX, lower, Nat.not_lt.mpr (Nat.le_add_right n i)]
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn n le_rfl⟩

theorem substitute {w : Word Y} (hw : Derives B w) (v : ℕ → Word Y) :
    Derives B (evaluate coeff v w) := by
  apply (project_iff _).mp
  rw [eval_after]
  exact sound (fun y => project B (coeff y)) universal (fun i => project B (v i)) hw

theorem inclusion_iff : Included B D ↔ WordSolution B D := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h _ (test_models B)
    obtain ⟨p, hp⟩ := representatives c
    refine ⟨fun z => erase (p z), fun d hd => ?_⟩
    obtain ⟨n, hn⟩ := fresh p d
    rw [← hn]
    apply substitute
    apply (project_iff _).mp
    rw [eval_after]
    simpa only [hp] using hc (fun i => project B (varX (n+i))) d hd
  · rintro ⟨s, hs⟩ H _ ⟨c, hc⟩
    refine ⟨fun z => FreeGroup.lift c (s z), fun v d hd => ?_⟩
    simpa only [eval_after, eval_embed, eval_var] using sound c hc v (hs d hd)

end K103
