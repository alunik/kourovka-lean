import Dual.Basic

/-!
On a part that cannot be split into two active pieces, restriction is
a single weighted ultrafilter evaluation. This implements the Boolean
splitting principle of Bergman (2014), Lemma 3, for the present group.
-/

noncomputable section
open Filter Set
namespace MaxDual

abbrev DualHom := G →+ ℤ

def res (h : DualHom) (A : Set ℕ) : DualHom := h.comp (cut A)

theorem res_apply (h : DualHom) (A : Set ℕ) (f : G) :
    res h A f = h (cut A f) := rfl

theorem res_res (h : DualHom) (A B : Set ℕ) : res (res h A) B = res h (A ∩ B) := by
  ext f
  change h (cut A (cut B f)) = h (cut (A ∩ B) f)
  congr 1
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;> simp [cut_val, hi, hj]

theorem res_univ (h : DualHom) : res h univ = h := by
  ext f
  change h (cut univ f) = h f
  congr 1
  exact Subtype.ext (by simp [cut_val])

theorem res_compl_add (h : DualHom) (A : Set ℕ) : res h A + res h Aᶜ = h := by
  ext f
  change h (cut A f) + h (cut Aᶜ f) = h f
  rw [← map_add]
  congr 1
  apply Subtype.ext
  funext i
  change (cut A f).val i + (cut Aᶜ f).val i = f.val i
  by_cases hi : i ∈ A <;> simp [cut_val, hi]

/-- Sets on which the entire homomorphism can be recovered. -/
def carrierFilter (h : DualHom) : Filter ℕ where
  sets := {A | res h A = h}
  univ_sets := res_univ h
  sets_of_superset := by
    intro A B ha hab
    change res h A = h at ha
    change res h B = h
    calc
      res h B = res (res h A) B := congrArg (fun g => res g B) ha.symm
      _ = h := by rw [res_res, inter_eq_self_of_subset_left hab, ha]
  inter_sets := by
    intro A B ha hb
    change res h A = h at ha
    change res h (A ∩ B) = h
    rw [← res_res, ha]
    exact hb

theorem atomic (h : DualHom) (hne : h ≠ 0)
    (hat : ∀ A, res h A = 0 ∨ res h Aᶜ = 0) :
    h ∈ Submodule.span ℤ (Set.range ev) := by
  have hu : ∀ A : Set ℕ, Aᶜ ∉ carrierFilter h ↔ A ∈ carrierFilter h := by
    intro A
    change res h Aᶜ ≠ h ↔ res h A = h
    have eq := res_compl_add h A
    rcases hat A with ha|ha
    · rw [ha, zero_add] at eq
      simp [eq, ha, Ne.symm hne]
    · rw [ha, add_zero] at eq
      simp [ha, eq, Ne.symm hne]
  let U := Ultrafilter.ofComplNotMemIff (carrierFilter h) hu
  have formula : h = h constOne • ev U := by
    ext f
    let z := ev U f
    change h f = h constOne * z
    rw [mul_comm]
    apply sub_eq_zero.mp
    apply vanishes
    intro k
    let B := {i : ℕ | (2 : ℤ)^k ∣ f.val i - z}
    have hB : res h B = h := show B ∈ (U : Filter ℕ) from ev_spec U f k
    let g : G := f - z • constOne
    have d : (2 : ℤ)^k ∣ h (cut B g) := by
      apply map_dvd
      intro i
      rw [cut_val]
      by_cases hi : i ∈ B
      · rw [indicator_of_mem hi]
        change (2 : ℤ)^k ∣ f.val i - z * 1
        rw [mul_one]
        exact hi
      · simp [hi]
    change (2 : ℤ)^k ∣ res h B g at d
    rw [hB] at d
    simpa [g, map_zsmul] using d
  rw [formula]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self U))

end MaxDual
