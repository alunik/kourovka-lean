import K1352.Many

namespace K1352.Forest
noncomputable section
open Classical
variable {I X Y : Type} {T : I → Theory} {F : Forest T X} {j : I} [AddCommGroup X]
variable (m : F.Matching F.beta j)
variable (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y)
include hadd

/-- At a sum, the chosen values of its summands determine the result. -/
theorem Matching.unique_sum {B : Model (T j) Y} {b : Y} {f g : X → Y}
    {A : Finset ℕ} (ha : 1 < A.card) (hf : Pres (F.m j) B f) (hg : Pres (F.m j) B g)
    (hf0 : F.Fixed j b f) (hg0 : F.Fixed j b g)
    (hf1 : ∀ n ∈ A, m.Rules b f (F.v n)) (hg1 : ∀ n ∈ A, m.Rules b g (F.v n))
    (hf2 : m.Rules b f (F.sv A)) (hg2 : m.Rules b g (F.sv A))
    (he : ∀ n ∈ A, f (F.v n) = g (F.v n)) : f (F.sv A) = g (F.sv A) := by
  suffices ∀ u : F.Unary, f (F.real u (F.sv A)) = g (F.real u (F.sv A)) by
    simpa using this F.gen
  intro u
  induction u using (measure fun t : F.Unary => F.ht (F.beta t.val)).wf.induction with
  | h u ih =>
    cases hr : F.root (F.beta u.val) with
    | none => exact (F.beta_root hadd u hr).elim
    | some i =>
      by_cases hi : i = j
      · subst i
        apply F.det ((F.sum_root hadd u A ha).trans hr) hf hg
        intro y hy
        rcases F.sum_kid hadd ha hy with hc | ⟨n,hn,h⟩ | ⟨v,rfl,h⟩
        · exact fixed_same hf hg hf0 hg0 hc
        · exact m.single_agree hf hg hf0 hg0 (hf1 n hn) (hg1 n hn) (he n hn) h
        · exact ih v h
      by_cases hu : F.root u.val = some i
      · exact ((hf2 i hi u hu).1 hr).trans ((hg2 i hi u hu).1 hr).symm
      obtain ⟨h,h',ht⟩ := m.backward i hi u hu hr
      have ef := (hf2 i hi _ h).2 h'
      have eg := (hg2 i hi _ h).2 h'
      rw [m.invol] at ef eg
      exact ef.symm.trans ((ih _ ht).trans eg)

end
end K1352.Forest
