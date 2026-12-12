import K1616.Defs

/-!
A signed matrix identity detecting both binary recursive words.

The words `false * foldW (i+1) true` are a prefix code.  They give enough
distinct consecutive blocks in the common prefix of both targets, without
having to count factors of any given length.
-/

noncomputable section
namespace K1616
namespace Detection

private def block (i : ℕ) : Word := FreeMonoid.of false * foldW (i+1) true

private def arrange {n : ℕ} (f : Fin n → ℕ) : Word :=
  (List.ofFn fun i => block (f i)).prod

private def testWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Bool) : Word :=
  FreeMonoid.of false * arrange (fun i => (σ i).val) *
    (FreeMonoid.of c * foldW (n+1) true)

private lemma earlier_prefix (m n : ℕ) (c : Bool) (h : m < n) :
    ∃ z : Word, foldW n c = foldW m false * z := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    by_cases e : m = n
    · subst m
      exact ⟨FreeMonoid.of c * foldW n true, by simp only [foldW, mul_assoc]⟩
    obtain ⟨z, hz⟩ := ih false (by omega)
    exact ⟨z * FreeMonoid.of c * foldW n true, by rw [foldW, hz]; simp only [mul_assoc]⟩

private lemma different_heads (n : ℕ) (u v : Word) :
    foldW (n+1) true * u ≠ foldW (n+1) false * v := by
  intro h
  simp only [foldW, mul_assoc] at h
  have h' := congrArg (fun w : Word => w.toList) (mul_left_cancel h)
  simp at h'

private lemma smaller_block {i j : ℕ} (hij : i < j) (u v : Word) :
    block i * u ≠ block j * v := by
  intro h
  obtain ⟨z, hz⟩ := earlier_prefix (i+1) (j+1) true (by omega)
  unfold block at h
  rw [hz] at h
  simp only [mul_assoc] at h
  exact different_heads i u (z * v) (mul_left_cancel h)

private lemma block_head {i j : ℕ} {u v : Word} (h : block i * u = block j * v) :
    i = j := by
  rcases lt_trichotomy i j with e | e | e
  · exact (smaller_block e u v h).elim
  · exact e
  · exact (smaller_block e v u h.symm).elim

/-- Unique parsing of any prescribed number of initial codewords. -/
private lemma parse {n : ℕ} (f g : Fin n → ℕ) (u v : Word)
    (h : arrange f * u = arrange g * v) : f = g ∧ u = v := by
  induction n with
  | zero =>
    exact ⟨Subsingleton.elim _ _, by simpa [arrange] using h⟩
  | succ n ih =>
    simp only [arrange, List.ofFn_succ, List.prod_cons, mul_assoc] at h
    have h₀ := block_head h
    rw [h₀] at h
    have ht := ih (fun i => f i.succ) (fun i => g i.succ) (mul_left_cancel h)
    refine ⟨funext ?_, ht.2⟩
    intro i
    exact Fin.cases h₀ (fun j => congrFun ht.1 j) i

private lemma initial_blocks (n : ℕ) :
    FreeMonoid.of false * arrange (fun i : Fin n => i.val) = foldW (n+1) false := by
  induction n with
  | zero => simp [arrange, foldW]
  | succ n ih =>
    unfold arrange at ih ⊢
    rw [List.ofFn_succ', List.prod_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← mul_assoc, ih, block]
    simp only [foldW, mul_assoc]

private lemma testWord_one (n : ℕ) (c : Bool) :
    testWord (1 : Equiv.Perm (Fin n)) c = foldW (n+2) c := by
  change FreeMonoid.of false * arrange (fun i : Fin n => i.val) *
    (FreeMonoid.of c * foldW (n+1) true) = _
  rw [initial_blocks]
  simp only [foldW, mul_assoc]

private lemma target_unique {n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Bool) :
    testWord σ a = foldW (n+2) c ↔ σ = 1 ∧ a = c := by
  constructor
  · intro h
    rw [← testWord_one n c] at h
    simp only [testWord, mul_assoc] at h
    obtain ⟨hσ, hc⟩ := parse _ _ _ _ (mul_left_cancel h)
    refine ⟨?_, FreeMonoid.of_injective (mul_right_cancel hc)⟩
    ext i
    exact congrFun hσ i
  · rintro ⟨rfl, rfl⟩
    exact testWord_one _ _

private lemma prod_length (l : List Word) :
    l.prod.length = (l.map FreeMonoid.length).sum := by
  induction l with
  | nil => simp
  | cons w l ih => simp only [List.prod_cons, FreeMonoid.length_mul, ih,
      List.map_cons, List.sum_cons]

private lemma folded_length (n : ℕ) (c : Bool) :
    (foldW n c).length = 2^n - 1 := by
  induction n generalizing c with
  | zero => simp [foldW]
  | succ n ih =>
    have h : 0 < 2^n := by positivity
    rw [foldW, FreeMonoid.length_mul, FreeMonoid.length_mul,
      FreeMonoid.length_of, ih, ih, pow_succ]
    omega

private lemma testWord_length {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Bool) :
    (testWord σ c).toList.length = 2^(n+2)-1 := by
  change (testWord σ c).length = _
  have he : (arrange fun i => (σ i).val).length =
      (arrange fun i : Fin n => i.val).length := by
    unfold arrange
    rw [prod_length, prod_length]
    exact ((σ.ofFn_comp_perm (fun i => block i.val)).map FreeMonoid.length).sum_eq
  rw [← folded_length (n+2) c, ← testWord_one]
  simp only [testWord, FreeMonoid.length_mul, he, Equiv.Perm.one_apply]

private def signQ {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℚ :=
  ((Equiv.Perm.sign σ : ℤ) : ℚ)

private def piece (n : ℕ) (c : Bool) : Poly :=
  ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single (testWord σ c) (signQ σ)

private lemma piece_coeff (n : ℕ) (a c : Bool) :
    (piece n a).coeff (foldW (n+2) c) = if a = c then 1 else 0 := by
  classical
  rw [piece, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, target_unique, signQ]
  · intro σ _ hσ
    simp [MonoidAlgebra.coeff_single, target_unique, hσ]
  · simp

private lemma piece_off_degree (n : ℕ) (c : Bool) (w : Word)
    (h : w.toList.length ≠ 2^(n+2)-1) : (piece n c).coeff w = 0 := by
  classical
  rw [piece, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hne : testWord σ c ≠ w := fun e => h (e ▸ testWord_length σ c)
  simp [MonoidAlgebra.coeff_single, hne]

/-- Alternating a product of more than d² matrices gives zero on every
tuple of matrices, by testing on tuples of distinct matrix units. -/
private lemma matrix_alt {d n : ℕ} (h : d*d < n) (v : Fin n → Mat d) :
    (∑ σ : Equiv.Perm (Fin n),
      signQ σ • (List.ofFn fun i => v (σ i)).prod) = 0 := by
  classical
  let f := MultilinearMap.mkPiAlgebraFin (Polynomial ℚ) n (Mat d)
  have hz : f.alternatization = 0 := by
    apply (Matrix.stdBasis (Polynomial ℚ) (Fin d) (Fin d)).ext_alternating
    intro g hg
    have hle := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_prod, Fintype.card_fin] at hle
    exact (h.not_ge hle).elim
  have hv : f.alternatization v = 0 := by rw [hz]; rfl
  rw [MultilinearMap.alternatization_apply] at hv
  simpa only [signQ, Units.smul_def, Int.cast_smul_eq_zsmul, f,
    MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply] using hv

private lemma piece_PI {d n : ℕ} (h : d*d < n) (c : Bool) : PI d (piece n c) := by
  intro a
  rw [← MonoidAlgebra.lift_apply (R := ℚ) (FreeMonoid.lift a) (piece n c)]
  let F := FreeMonoid.lift a
  let v : Fin n → Mat d := fun i => F (block i.val)
  rw [piece, map_sum]
  simp only [MonoidAlgebra.lift_single]
  calc
    _ = F (FreeMonoid.of false) *
        (∑ σ : Equiv.Perm (Fin n), signQ σ • (List.ofFn fun i => v (σ i)).prod) *
        F (FreeMonoid.of c * foldW (n+1) true) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro σ _
      simp only [testWord, arrange, map_mul, map_list_prod, List.map_ofFn,
        Function.comp_def, mul_smul_comm, smul_mul_assoc, v, F]
    _ = 0 := by rw [matrix_alt h, mul_zero, zero_mul]

end Detection

open Detection

theorem detect (d : ℕ) : ∃ (k : ℕ) (H : Poly), 0 < k ∧ Homog (2^k-1) H ∧
    PI d H ∧ ∀ c, H.coeff (foldW k c) = 1 := by
  let n := d*d+1
  refine ⟨n+2, piece n false + piece n true, by omega, ?_, ?_, ?_⟩
  · intro w hw
    by_contra h
    exact hw (by simp [piece_off_degree n false w h, piece_off_degree n true w h])
  · intro a
    rw [← MonoidAlgebra.lift_apply (R := ℚ) (FreeMonoid.lift a) _, map_add]
    have hf := piece_PI (d := d) (n := n) (by unfold n; omega) false a
    have ht := piece_PI (d := d) (n := n) (by unfold n; omega) true a
    rw [MonoidAlgebra.lift_apply, MonoidAlgebra.lift_apply, hf, ht, zero_add]
  · intro c
    cases c <;> simp [piece_coeff]

end K1616
