import K1252.FiberRank
import K1252.HollandRank

/-!
The reverse identity at one bi-ordered target translation tuple gives the
second rank bound. Neither a universal reverse identity nor a separate
regularity theorem for substitutions is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {H K G : Type}

theorem translate_injective [Group G] [LinearOrder G] [MulRightMono G] :
    Function.Injective (translate G) := by
  intro a b h
  simpa only [act_translate, one_mul] using congrArg (act (1 : G)) h

variable [LinearOrder (FreeGroup K)] [MulRightMono (FreeGroup K)]
  [MulLeftMono (FreeGroup K)] {T : K → Term H} {S : H → Term K}

theorem reverse_at_letters (h : run T (run S (letterAction K)) = letterAction K) :
    run T (run S FreeGroup.of) = FreeGroup.of := by
  rw [letterAction, run_translate, run_translate] at h
  exact funext fun j => translate_injective (congrFun h j)

/-- A split pair that recovers the target letters in one bi-ordered lift
has equal input and output ranks. No finiteness assumption is needed. -/
theorem balance (hs : Split T S) (h : run T (run S (letterAction K)) = letterAction K) :
    Nonempty (H ≃ K) := by
  have ht : Cardinal.mk K ≤ Cardinal.mk H := by
    let φ : FreeGroup K →* Multiplicative (K →₀ ℚ) :=
      FreeGroup.lift fun j => Multiplicative.ofAdd (Finsupp.single j (1 : ℚ))
    apply cardinal_le_of_recover T (run S FreeGroup.of) φ
    intro j
    rw [reverse_at_letters h]
    simp [φ]
  exact Cardinal.eq.mp (le_antisymm hs.cardinal_le ht)

end K1252.Fiber
