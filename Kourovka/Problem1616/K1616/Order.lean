import K1616.Defs

noncomputable section

namespace K1616
namespace MatrixLex

open OrderDual

/-- Choose a rational basis and compare the finitely supported coordinates
lexicographically. The same difference then gives the same comparison. -/
theorem coefficientOrder (S : Type) [Ring S] [Algebra ℚ S] :
    ∃ _o : LinearOrder S, ∀ a b c d : S, d - c = b - a → a < b → c < d := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex ℚ S) := linearOrderOfSTO WellOrderingRel
  let r := (Module.Free.chooseBasis ℚ S).repr
  let : LinearOrder S := LinearOrder.lift' (fun a => toLex (r a))
    (fun _ _ h => r.injective (toLex.injective h))
  refine ⟨inferInstance, ?_⟩
  intro a b c d h hab
  have shift : a + (c - a) < b + (c - a) := by
    change toLex (r (a + (c - a))) < toLex (r (b + (c - a)))
    rw [map_add r a, map_add r b, toLex_add, toLex_add]
    exact add_lt_add_left (show toLex (r a) < toLex (r b) from hab) _
  rwa [show a + (c - a) = c by abel, show b + (c - a) = b - a + c by abel,
    ← h, sub_add_cancel] at shift

/-- Read degrees in increasing order. Within a degree, read the bottom
row first, then proceed upwards, reading each row from left to right. -/
abbrev Pos := ℕ ×ₗ ((Fin 3)ᵒᵈ ×ₗ Fin 3)

def pos (n : ℕ) (i j : Fin 3) : Pos := toLex (n, toLex (toDual i, j))

abbrev PM (S : Type) [Ring S] := Matrix (Fin 3) (Fin 3) (Polynomial S)

variable {S : Type} [Ring S]

def line (A : PM S) (p : Pos) : S :=
  (A (ofDual (ofLex (ofLex p).2).1) (ofLex (ofLex p).2).2).coeff (ofLex p).1

theorem line_injective : Function.Injective (line (S := S)) := by
  intro A B h
  ext i j n
  exact congrFun h (pos n i j)

theorem line_sub (A B : PM S) (p : Pos) :
    line (A - B) p = line A p - line B p := by
  simp only [line, Matrix.sub_apply, Polynomial.coeff_sub]

def Tri (M : PM S) : Prop :=
  ∀ i j, j ≤ i → (M i j).coeff 0 = if i = j then 1 else 0

/-- When the second factor vanishes below degree n, the product in
degree n depends only on the constant term of the first factor. -/
theorem coeff_left (x y : Polynomial S) (n : ℕ) (h : ∀ d < n, y.coeff d = 0) :
    (x * y).coeff n = x.coeff 0 * y.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, n)]
  · rintro ⟨i, j⟩ hij hne
    have he : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    simp only [ne_eq, Prod.mk.injEq] at hne
    change x.coeff i * y.coeff j = 0
    rw [h j (by omega), mul_zero]
  · simp

theorem coeff_right (x y : Polynomial S) (n : ℕ) (h : ∀ d < n, x.coeff d = 0) :
    (x * y).coeff n = x.coeff n * y.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rintro ⟨i, j⟩ hij hne
    have he : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    simp only [ne_eq, Prod.mk.injEq] at hne
    change x.coeff i * y.coeff j = 0
    rw [h i (by omega), zero_mul]
  · simp

/-- In left multiplication, the constant upper triangular part can add
only entries from lower rows, all of which have already vanished. -/
theorem leading_left (M : PM S) (hM : Tri M) (N : PM S) (p : Pos)
    (hz : ∀ q < p, line N q = 0) : line (M * N) p = line N p := by
  let n := (ofLex p).1
  let i := ofDual (ofLex (ofLex p).2).1
  let j := (ofLex (ofLex p).2).2
  have he (k : Fin 3) :
      (M i k * N k j).coeff n = (M i k).coeff 0 * (N k j).coeff n :=
    coeff_left _ _ _ fun d hd => hz (pos d k j) (Prod.Lex.lt_iff.mpr (.inl hd))
  change ((M * N) i j).coeff n = (N i j).coeff n
  rw [Matrix.mul_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · rw [he, hM i i le_rfl, ite_eq_left rfl, one_mul]
  · intro k _ hki
    rw [he]
    rcases lt_or_gt_of_ne hki with hk | hk
    · rw [hM i k hk.le, ite_eq_right hki.symm, zero_mul]
    · have h : (N k j).coeff n = 0 :=
        hz (pos n k j) (Prod.Lex.lt_iff.mpr (.inr ⟨rfl, Prod.Lex.lt_iff.mpr (.inl hk)⟩))
      rw [h, mul_zero]
  · simp

/-- On the right, the possible extra entries come from earlier columns. -/
theorem leading_right (M : PM S) (hM : Tri M) (N : PM S) (p : Pos)
    (hz : ∀ q < p, line N q = 0) : line (N * M) p = line N p := by
  let n := (ofLex p).1
  let i := ofDual (ofLex (ofLex p).2).1
  let j := (ofLex (ofLex p).2).2
  have he (k : Fin 3) :
      (N i k * M k j).coeff n = (N i k).coeff n * (M k j).coeff 0 :=
    coeff_right _ _ _ fun d hd => hz (pos d i k) (Prod.Lex.lt_iff.mpr (.inl hd))
  change ((N * M) i j).coeff n = (N i j).coeff n
  rw [Matrix.mul_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · rw [he, hM j j le_rfl, ite_eq_left rfl, mul_one]
  · intro k _ hkj
    rw [he]
    rcases lt_or_gt_of_ne hkj with hk | hk
    · have h : (N i k).coeff n = 0 :=
        hz (pos n i k) (Prod.Lex.lt_iff.mpr
          (.inr ⟨rfl, Prod.Lex.lt_iff.mpr (.inr ⟨rfl, hk⟩)⟩))
      rw [h, zero_mul]
    · rw [hM k j hk.le, ite_eq_right hkj, mul_zero]
  · simp

/-- Carry a comparison through a map which respects differences and fixes
the first possibly nonzero coefficient. -/
theorem compare_map [LinearOrder S]
    (shift : ∀ a b c d : S, d - c = b - a → a < b → c < d)
    (F : PM S → PM S) (hsub : ∀ X Y, F (X - Y) = F X - F Y)
    (hl : ∀ N p, (∀ q < p, line N q = 0) → line (F N) p = line N p)
    (A B : PM S) (h : toLex (line A) < toLex (line B)) :
    toLex (line (F A)) < toLex (line (F B)) := by
  obtain ⟨p, hbefore, hlt⟩ := h
  have hd (r : Pos) (hr : r ≤ p) :
      line (F B) r - line (F A) r = line B r - line A r := by
    rw [← line_sub, ← line_sub, ← hsub]
    apply hl
    intro q hq
    rw [line_sub]
    exact sub_eq_zero.mpr (hbefore q (hq.trans_le hr)).symm
  refine ⟨p, ?_, shift _ _ _ _ (hd p le_rfl) hlt⟩
  intro q hq
  exact (sub_eq_zero.mp ((hd q hq.le).trans (sub_eq_zero.mpr (hbefore q hq).symm))).symm

end MatrixLex

open MatrixLex

/-- Faithful polynomial matrix representations with upper unitriangular
constant terms admit a two-sided invariant linear order. -/
theorem biOrder {G S : Type} [Group G] [Ring S] [Algebra ℚ S]
    (ρ : G →* Matrix (Fin 3) (Fin 3) S) (inj : Function.Injective ρ)
    (σ : S →+* Polynomial S) (faith : Function.Injective σ)
    (tri : ∀ g i j, j ≤ i → (σ (ρ g i j)).coeff 0 = if i = j then 1 else 0) :
    ∃ _o : LinearOrder G, ∀ a b c : G, a < b → c*a < c*b ∧ a*c < b*c := by
  obtain ⟨ord, shift⟩ := coefficientOrder S
  let A : G →* PM S := σ.mapMatrix.toMonoidHom.comp ρ
  have ha : Function.Injective A := by
    intro g h e
    apply inj
    ext i j
    exact faith (congrArg (fun M : PM S => M i j) e)
  have ht (c : G) : Tri (A c) := tri c
  let f (g : G) := toLex (line (A g))
  have hf : Function.Injective f := fun _ _ e =>
    ha (line_injective (toLex.injective e))
  refine ⟨LinearOrder.lift' f hf, ?_⟩
  intro a b c hab
  change toLex (line (A a)) < toLex (line (A b)) at hab
  change toLex (line (A (c*a))) < toLex (line (A (c*b))) ∧
    toLex (line (A (a*c))) < toLex (line (A (b*c)))
  simp only [map_mul]
  exact ⟨compare_map shift (A c * ·) (mul_sub (A c)) (leading_left _ (ht c)) _ _ hab,
    compare_map shift (· * A c) (fun X Y => sub_mul X Y (A c)) (leading_right _ (ht c)) _ _ hab⟩

end K1616
