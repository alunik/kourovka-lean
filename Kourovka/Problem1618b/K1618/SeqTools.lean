import Mathlib

/-! Auxiliary facts about finitely supported coordinates and their highest-difference order. -/

noncomputable section
namespace K1618

namespace SeqTools

variable {ι A B : Type} [Semiring ι] [LinearOrder ι] [IsStrictOrderedRing ι]
  [AddCommGroup A] [AddCommGroup B]

def restrict (f : B →+ A) (j : ι) (b : ι →₀ B) : ℕ →₀ A :=
  Finsupp.mapRange f (map_zero f)
    (Finsupp.comapDomain (fun i : ℕ => j + (i : ι)) b
      (fun _ _ _ _ h => Nat.cast_injective (R := ι) (add_left_cancel h)))

@[simp] theorem restrict_apply (f : B →+ A) (j : ι) (b : ι →₀ B) (i : ℕ) :
    restrict f j b i = f (b (j + (i : ι))) := rfl

def act (L : ι → AddAut B) (b : ι →₀ B) : ι →₀ B :=
  Finsupp.onFinset b.support (fun i => L i (b i)) (by
    intro i hi
    rw [Finsupp.mem_support_iff]
    intro e
    exact hi (by simp [e]))

omit [Semiring ι] [LinearOrder ι] [IsStrictOrderedRing ι] in
@[simp] theorem act_apply (L : ι → AddAut B) (b : ι →₀ B) (i : ι) :
    act L b i = L i (b i) := rfl

def slide (k : ℤ) (b : ℤ →₀ B) : ℤ →₀ B :=
  Finsupp.comapDomain (fun i : ℤ => i - k) b (fun _ _ _ _ h => sub_left_injective h)

@[simp] theorem slide_apply (k : ℤ) (b : ℤ →₀ B) (i : ℤ) :
    slide k b i = b (i - k) := rfl

theorem slide_lt [LinearOrder B] (k : ℤ) {a b : ℤ →₀ B}
    (h : toColex a < toColex b) :
    toColex (slide k a) < toColex (slide k b) := by
  obtain ⟨i, he, hi⟩ := Finsupp.Colex.lt_iff.mp h
  apply Finsupp.Colex.lt_iff.mpr
  refine ⟨i+k, ?_, ?_⟩
  · intro j hj
    change a (j - k) = b (j - k)
    exact he _ (by omega)
  · change a (i + k - k) < b (i + k - k)
    rw [add_sub_cancel_right]
    exact hi

end SeqTools

end K1618
