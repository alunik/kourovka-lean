import K345.Basic

namespace K345
-- Normalize the two embeddings of finite ordinals before linear arithmetic.
local macro "bound_index" : tactic =>
  `(tactic| ((try simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff,
    Fin.val_castAdd, Fin.val_natAdd] at *) <;> omega))

open Matrix
noncomputable section
variable {n : ℕ}

def diag2 (n : ℕ) : Mat n →+* Mat (n+n) where
  toFun A := reindexRingEquiv ℤ finSumFinEquiv (fromBlocks A 0 0 A)
  map_zero' := by simp
  map_one' := by rw [fromBlocks_one, map_one]
  map_add' A B := by rw [← map_add]; simp [fromBlocks_add]
  map_mul' A B := by rw [← map_mul]; simp [fromBlocks_multiply]

def twice (n : ℕ) : MU n →* MU (n+n) := Units.map (diag2 n).toMonoidHom

@[simp] theorem twice_ll (x : MU n) (i j : Fin n) :
    (twice n x).val (i.castAdd n) (j.castAdd n) = x.val i j := by
  change fromBlocks x.val 0 0 x.val (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
  simp only [finSumFinEquiv_symm_apply_castAdd]; rfl

@[simp] theorem twice_rr (x : MU n) (i j : Fin n) :
    (twice n x).val (Fin.natAdd n i) (Fin.natAdd n j) = x.val i j := by
  change fromBlocks x.val 0 0 x.val (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
  simp only [finSumFinEquiv_symm_apply_natAdd]; rfl

@[simp] theorem twice_lr (x : MU n) (i j : Fin n) :
    (twice n x).val (i.castAdd n) (Fin.natAdd n j) = 0 := by
  change fromBlocks x.val 0 0 x.val (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]; rfl

@[simp] theorem twice_rl (x : MU n) (i j : Fin n) :
    (twice n x).val (Fin.natAdd n i) (j.castAdd n) = 0 := by
  change fromBlocks x.val 0 0 x.val (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]; rfl

theorem twice_inj (n : ℕ) : Function.Injective (twice n) := by
  intro x y h
  apply Units.ext
  ext i j
  rw [← twice_ll x, ← twice_ll y, h]

theorem upper_iff {x : MU n} :
    Upper x ↔ ∀ i j, j ≤ i → x.val i j = if i = j then 1 else 0 := by
  simp only [Upper, Strict, Matrix.sub_apply, Matrix.one_apply, sub_eq_zero]

theorem twice_upper {x : MU n} (hx : Upper x) : Upper (twice n x) := by
  rw [upper_iff] at *
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [twice_ll, twice_lr, twice_rl, twice_rr, Fin.castAdd_inj, Fin.natAdd_inj]
  · exact fun h => hx _ _ (by bound_index)
  · intro h; bound_index
  · intro _; split <;> first | rfl | bound_index
  · exact fun h => hx _ _ (by bound_index)

theorem twice_ut {x : MU n} (hx : x ∈ ut n) : twice n x ∈ ut (n+n) :=
  ⟨twice_upper hx.1, by rw [← map_inv]; exact twice_upper hx.2⟩

theorem twice_even {x : MU n} : EvenM (twice n x) ↔ EvenM x := by
  simp only [EvenM, Matrix.sub_apply, Matrix.one_apply]
  constructor
  · intro h i j
    simpa using h (i.castAdd n) (j.castAdd n)
  · intro h i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [twice_ll, twice_lr, twice_rl, twice_rr, Fin.castAdd_inj, Fin.natAdd_inj]
    · exact h _ _
    · split <;> bound_index
    · split <;> bound_index
    · exact h _ _

theorem twice_leading {x : MU n} (hx : LeadingOdd x) : LeadingOdd (twice n x) := by
  obtain ⟨i,j,hij,ho,hs⟩ := hx
  refine ⟨i.castAdd n, j.castAdd n, by bound_index, by simpa using ho, ?_⟩
  intro a b
  cases a using Fin.addCases <;> cases b using Fin.addCases <;>
    simp only [twice_ll, twice_lr, twice_rl, twice_rr] <;> intro hab hd
  · exact hs _ _ (by bound_index) (by bound_index)
  · trivial
  · trivial
  · exact hs _ _ (by bound_index) (by bound_index)

end
end K345
