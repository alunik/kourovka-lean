import Mathlib
import Kourovka1489.Digits

/-!
# Jacobi identities along a sequence of one-dimensional components

Read the layers backwards, starting at a generator u₀ just before the final
layer. In a word containing one y and n copies of x, the contribution of y
depends on the number of x's to its right. Jacobi takes a forward difference
in this position variable. Normalizing by the all-x word then produces the
signed binomial identity used to count distinct kernels.
-/

namespace Kourovka1489.Jacobi

open Finset
open scoped TensorProduct

variable {F G : Type*} [Field F] [LieRing G] [LieAlgebra F G]

/-- A left-normed bracket with n copies of x after v. -/
def chain (x v : G) : ℕ → G
  | 0 => v
  | n+1 => ⁅chain x v n, x⁆

lemma chain_add (x v : G) (n k : ℕ) :
    chain x v (n+k) = chain x (chain x v n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, chain, ih, chain]

lemma chain_succ (x v : G) (n : ℕ) : chain x v (n+1) = chain x ⁅v,x⁆ n := by
  rw [Nat.add_comm n 1, chain_add]
  rfl

lemma chain_smul (x v : G) (n : ℕ) (c : F) : chain x (c • v) n = c • chain x v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, ih, smul_lie, chain]

/-- Right bracketing followed by a linear functional. -/
def afterX (φ : Module.Dual F G) (x : G) : Module.Dual F G where
  toFun v := φ ⁅v,x⁆
  map_add' v w := by rw [add_lie, map_add]
  map_smul' c v := by rw [smul_lie, map_smul]; rfl

/-- Jacobi in difference form, with an arbitrary common scalar factor. -/
lemma jacobi_difference (x y v : G) (φ : Module.Dual F G) (f : ℕ → F)
    (B : F) (n t : ℕ)
    (h : ∀ k ≤ n, φ (chain x ⁅chain x v (n-k),y⁆ k) = f (t+k) * B) :
    φ ⁅v,chain x y n⁆ = ((fwdDiff (1:ℕ))^[n] f) t * B := by
  induction n generalizing v φ t with
  | zero => exact h 0 (le_refl _)
  | succ n ih =>
    have hl : afterX φ x ⁅v,chain x y n⁆ =
        ((fwdDiff (1:ℕ))^[n] f) (t+1) * B := by
      apply ih
      intro k hk
      have h' := h (k+1) (Nat.succ_le_succ hk)
      rw [Nat.succ_sub_succ_eq_sub, show t + (k+1) = t+1+k by omega] at h'
      exact h'
    have hr : φ ⁅⁅v,x⁆,chain x y n⁆ = ((fwdDiff (1:ℕ))^[n] f) t * B := by
      apply ih
      intro k hk
      have h' := h k (by omega)
      rw [show n+1-k = n-k+1 by omega, chain_succ] at h'
      exact h'
    change φ ⁅⁅v,chain x y n⁆,x⁆ = _ at hl
    have hj : ⁅v,⁅chain x y n,x⁆⁆ =
        ⁅⁅v,chain x y n⁆,x⁆ - ⁅⁅v,x⁆,chain x y n⁆ := by
      rw [leibniz_lie, sub_eq_add_neg, lie_skew]
    rw [chain, hj, map_sub, hl, hr, Function.iterate_succ_apply']
    exact (sub_mul _ _ _).symm

lemma sign_product (k n : ℕ) (h : k ≤ n) :
    (-1 : F) ^ n * (-1 : F) ^ (n-k) = (-1 : F) ^ k := by
  rw [← pow_add, show n + (n-k) = k + 2 * (n-k) by omega, pow_add, pow_mul,
    neg_one_sq, one_pow, mul_one]

/-- Removing the k = 0 term gives the desired signs in the backwards indexing. -/
lemma difference_zero (f : ℕ → F) (n : ℕ)
    (h : ((fwdDiff (1:ℕ))^[n] f) 0 = 0) :
    (∑ k ∈ Icc 1 n, (-1 : F)^k * (n.choose k : F) * f k) = -f 0 := by
  rw [fwdDiff_iter_eq_sum_shift] at h
  have hs : (∑ k ∈ range (n+1), (-1 : F)^k * (n.choose k : F) * f k) = 0 := by
    have h' := congrArg (fun z : F => (-1:F)^n * z) h
    simp only [mul_zero, mul_sum] at h'
    refine Eq.trans ?_ h'
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, smul_eq_mul, mul_one, zero_add]
    rw [← mul_assoc, ← mul_assoc, sign_product k n hkn]
  have he : range (n+1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [he, sum_insert (by simp), pow_zero, Nat.choose_zero_right, Nat.cast_one,
    one_mul, one_mul] at hs
  exact eq_neg_of_add_eq_zero_right hs

/-- A string whose transitions for x are nonzero. -/
lemma all_x (x : G) (u : ℕ → G) (a : ℕ → F) (n : ℕ)
    (ha : ∀ k ∈ Icc 1 n, a k ≠ 0)
    (hx : ∀ k ∈ Icc 1 n, ⁅u k,x⁆ = a k • u (k-1)) :
    ∀ k ≤ n, ∃ c : F, c ≠ 0 ∧ chain x (u n) (n-k) = c • u k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact ⟨1, one_ne_zero, by rw [Nat.sub_self, chain, one_smul]⟩
  | succ n ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with he | hk'
    · subst k
      exact ⟨1, one_ne_zero, by rw [Nat.sub_self, chain, one_smul]⟩
    have hs : Icc 1 n ⊆ Icc 1 (n+1) := Icc_subset_Icc_right (Nat.le_succ _)
    obtain ⟨c, hc, he⟩ := ih (fun j hj => ha j (hs hj)) (fun j hj => hx j (hs hj)) k
      (Nat.le_of_lt_succ hk')
    have hn : n+1 ∈ Icc 1 (n+1) := mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩
    refine ⟨a (n+1) * c, mul_ne_zero (ha _ hn) hc, ?_⟩
    rw [show n+1-k = n-k+1 by omega, chain_succ, hx _ hn, Nat.add_sub_cancel,
      chain_smul, he, smul_smul]


/-- One replacement of x by y produces exactly the ratio of the two
transition scalars at that position. At position zero the transition
scalars are measured by the terminal functional. -/
lemma one_replacement (x y : G) (u : ℕ → G) (φ : Module.Dual F G)
    (a b : ℕ → F) (n : ℕ) (ha : ∀ k ≤ n, a k ≠ 0)
    (hx : ∀ k ∈ Icc 1 n, ⁅u k,x⁆ = a k • u (k-1))
    (hy : ∀ k ∈ Icc 1 n, ⁅u k,y⁆ = b k • u (k-1))
    (ha₀ : φ ⁅u 0,x⁆ = a 0) (hb₀ : φ ⁅u 0,y⁆ = b 0)
    (k : ℕ) (hk : k ≤ n) :
    φ (chain x ⁅chain x (u n) (n-k),y⁆ k) =
      b k / a k * φ (chain x (u n) (n+1)) := by
  obtain ⟨c, _, hc⟩ := all_x x u a n (fun j hj => ha j (mem_Icc.mp hj).2) hx k hk
  have ht : chain x (u n) (n+1) = chain x ⁅chain x (u n) (n-k),x⁆ k := by
    rw [show n+1 = (n-k+1)+k by omega, chain_add]
    rfl
  rw [ht, hc, smul_lie, smul_lie, chain_smul, chain_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  have hne := ha k hk
  by_cases h0 : k = 0
  · subst k
    rw [chain, chain, hb₀, ha₀]
    field_simp
  · have hkn : k ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, hk⟩
    rw [hy _ hkn, hx _ hkn, chain_smul, chain_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    field_simp

/-- The rational identity in a singleton string, over any scalar field.
All input brackets are in the Lie algebra, including the single vanishing
condition for the degree n+1 bracket tested at the end of the string. -/
theorem ratio_sum (x y : G) (u : ℕ → G) (φ : Module.Dual F G)
    (a b : ℕ → F) (n : ℕ) (ha : ∀ k ≤ n, a k ≠ 0)
    (hx : ∀ k ∈ Icc 1 n, ⁅u k,x⁆ = a k • u (k-1))
    (hy : ∀ k ∈ Icc 1 n, ⁅u k,y⁆ = b k • u (k-1))
    (ha₀ : φ ⁅u 0,x⁆ = a 0) (hb₀ : φ ⁅u 0,y⁆ = b 0)
    (hkill : φ ⁅u n, chain x y n⁆ = 0) :
    (∑ k ∈ Icc 1 n, (-1 : F)^k * (n.choose k : F) * (b k / a k)) = -(b 0 / a 0) := by
  let f : ℕ → F := fun k => b k / a k
  let B := φ (chain x (u n) (n+1))
  have hB : B ≠ 0 := by
    obtain ⟨c, hc, he⟩ := all_x x u a n (fun j hj => ha j (mem_Icc.mp hj).2) hx 0
      (Nat.zero_le n)
    rw [Nat.sub_zero] at he
    unfold B
    rw [chain, he, smul_lie, map_smul, smul_eq_mul, ha₀]
    exact mul_ne_zero hc (ha 0 (Nat.zero_le _))
  have h := jacobi_difference x y (u n) φ f B n 0 (by
    intro k hk
    rw [zero_add]
    exact one_replacement x y u φ a b n ha hx hy ha₀ hb₀ k hk)
  rw [hkill] at h
  exact difference_zero f n ((mul_eq_zero.mp h.symm).resolve_right hB)


/-- The action of a chosen homogeneous generator on the left. -/
def bracketMap (F : Type*) [Field F] [LieAlgebra F G] (u : G) : G →ₗ[F] G where
  toFun w := ⁅u,w⁆
  map_add' _ _ := lie_add _ _ _
  map_smul' _ _ := lie_smul _ _ _

/-- A terminal bracket of rank at least two can be tested by a linear
functional annihilating every bracket coming from a fixed narrow grade. -/
lemma exists_test {E : Type*} [AddCommGroup E] [Module F E]
    [Module.Finite F G] (D : E →ₗ[F] G) (v : G) (W : Submodule F G)
    (hD : 2 ≤ Module.finrank F (LinearMap.range D))
    (hW : Module.finrank F W ≤ 1) :
    ∃ φ : Module.Dual F G, φ.comp D ≠ 0 ∧ ∀ w ∈ W, φ ⁅v,w⁆ = 0 := by
  let R := W.map (bracketMap F v)
  have hr : Module.finrank F R ≤ 1 := (Submodule.finrank_map_le _ _).trans hW
  have hnot : ¬ LinearMap.range D ≤ R := by
    intro hle
    have hh := Submodule.finrank_mono hle
    omega
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  obtain ⟨φ, hφ, hk⟩ := Submodule.exists_le_ker_of_notMem he
  refine ⟨φ, ?_, ?_⟩
  · exact fun h => hφ (congrArg (fun z : Module.Dual F E => z e) h)
  · exact fun w hw => hk (show ⁅v,w⁆ ∈ R from ⟨w, hw, rfl⟩)


section ScalarExtension

open TensorProduct LieAlgebra.ExtendScalars

variable {E L ι : Type*} [AddCommGroup E] [Module F E] [Field L] [Algebra F L]
  [Fintype ι]

/-- A point of the scalar extension of E is a linear evaluation x on its dual.
Here we send it directly into the extended Lie algebra. -/
noncomputable def liftGen (b : Module.Basis ι F E) (gen : E →ₗ[F] G)
    (x : Module.Dual F E →ₗ[F] L) : L ⊗[F] G :=
  ∑ i, (x (b.coord i)) ⊗ₜ[F] (gen (b i))

lemma dual_decomp (b : Module.Basis ι F E) (x : Module.Dual F E →ₗ[F] L)
    (f : Module.Dual F E) :
    (∑ i, f (b i) • x (b.coord i)) = x f := by
  have h := congrArg x (b.sum_dual_apply_smul_coord f)
  rw [map_sum] at h
  simpa only [map_smul] using h

lemma lift_transition (b : Module.Basis ι F E) (gen : E →ₗ[F] G)
    (x : Module.Dual F E →ₗ[F] L) {u v : G} (f : Module.Dual F E)
    (h : ∀ e, ⁅u,gen e⁆ = f e • v) :
    ⁅(1:L) ⊗ₜ[F] u, liftGen b gen x⁆ = x f • ((1:L) ⊗ₜ[F] v) := by
  simp only [liftGen, lie_sum, bracket_tmul, one_mul, h, ← smul_tmul,
    ← sum_tmul, dual_decomp, smul_tmul', smul_eq_mul, mul_one]

lemma lift_terminal (b : Module.Basis ι F E) (gen : E →ₗ[F] G)
    (x : Module.Dual F E →ₗ[F] L) (u : G) (φ : Module.Dual F G) :
    (Module.Dual.baseChange L φ) ⁅(1:L) ⊗ₜ[F] u, liftGen b gen x⁆ =
      x (φ.comp ((bracketMap F u).comp gen)) := by
  simp only [liftGen, lie_sum, map_sum, bracket_tmul, one_mul,
    Module.Dual.baseChange_apply_tmul]
  exact dual_decomp b x (φ.comp ((bracketMap F u).comp gen))

lemma lift_mem (b : Module.Basis ι F E) (gen : E →ₗ[F] G)
    (x : Module.Dual F E →ₗ[F] L) (W : Submodule F G) (h : ∀ e, gen e ∈ W) :
    liftGen b gen x ∈ W.baseChange L := by
  unfold liftGen
  exact Submodule.sum_mem _ fun i _ => Submodule.tmul_mem_baseChange_of_mem _ (h (b i))

lemma lift_step (b : Module.Basis ι F E) (gen : E →ₗ[F] G)
    (x : Module.Dual F E →ₗ[F] L) (W U : Submodule F G)
    (h : ∀ w ∈ W, ∀ e, ⁅w,gen e⁆ ∈ U)
    {v : L ⊗[F] G} (hv : v ∈ W.baseChange L) :
    ⁅v,liftGen b gen x⁆ ∈ U.baseChange L := by
  obtain ⟨z,rfl⟩ := hv
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    rw [LinearMap.baseChange_tmul, liftGen, lie_sum]
    apply Submodule.sum_mem
    intro i _
    rw [bracket_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (h _ w.property _)
  | add z z' hz hz' =>
    rw [map_add, add_lie]
    exact Submodule.add_mem _ hz hz'

lemma lift_chain_mem (b : Module.Basis ι F E) (gen : E →ₗ[F] G)
    (x y : Module.Dual F E →ₗ[F] L) (W : ℕ → Submodule F G)
    (h1 : ∀ e, gen e ∈ W 1)
    (hstep : ∀ i, 0 < i → ∀ w ∈ W i, ∀ e, ⁅w,gen e⁆ ∈ W (i+1)) (n : ℕ) :
    chain (liftGen b gen x) (liftGen b gen y) n ∈ (W (n+1)).baseChange L := by
  induction n with
  | zero => exact lift_mem b gen y (W 1) h1
  | succ n ih => exact lift_step b gen x _ _ (hstep _ (Nat.succ_pos n)) ih

lemma lift_vanish (u : G) (φ : Module.Dual F G) (W : Submodule F G)
    (h : ∀ w ∈ W, φ ⁅u,w⁆ = 0)
    {v : L ⊗[F] G} (hv : v ∈ W.baseChange L) :
    (Module.Dual.baseChange L φ) ⁅(1:L) ⊗ₜ[F] u,v⁆ = 0 := by
  obtain ⟨z,rfl⟩ := hv
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    rw [LinearMap.baseChange_tmul, bracket_tmul, Module.Dual.baseChange_apply_tmul,
      Submodule.subtype_apply, h _ w.property, zero_smul]
  | add z z' hz hz' => rw [map_add, lie_add, map_add, hz, hz', add_zero]

end ScalarExtension


/-- Given the terminal rank and the degree n+1 bound over the original
field, derive the partial-fraction identity over every scalar extension.
The functional ψ itself is defined over the original field. -/
theorem rational_identity {E : Type*} [AddCommGroup E] [Module F E]
    [Module.Finite F E] [Module.Finite F G] (L : Type*) [Field L] [Algebra F L]
    (gen : E →ₗ[F] G) (W : ℕ → Submodule F G) (u : ℕ → G)
    (forms : ℕ → Module.Dual F E) (n : ℕ)
    (h1 : ∀ e, gen e ∈ W 1)
    (hstep : ∀ i, 0 < i → ∀ w ∈ W i, ∀ e, ⁅w,gen e⁆ ∈ W (i+1))
    (hD : 2 ≤ Module.finrank F (LinearMap.range ((bracketMap F (u 0)).comp gen)))
    (hW : Module.finrank F (W (n+1)) ≤ 1)
    (htr : ∀ k ∈ Icc 1 n, ∀ e, ⁅u k,gen e⁆ = forms k e • u (k-1)) :
    ∃ ψ : Module.Dual F E, ψ ≠ 0 ∧
      ∀ x y : Module.Dual F E →ₗ[F] L, x ψ ≠ 0 →
        (∀ k ∈ Icc 1 n, x (forms k) ≠ 0) →
        (∑ k ∈ Icc 1 n, (-1 : L)^k * (n.choose k : L) * (y (forms k) / x (forms k))) =
          -(y ψ / x ψ) := by
  let D := (bracketMap F (u 0)).comp gen
  obtain ⟨φ, hφ, hkill⟩ := exists_test D (u n) (W (n+1)) hD hW
  let ψ : Module.Dual F E := φ.comp D
  refine ⟨ψ, hφ, ?_⟩
  intro x y hx₀ hx
  let b := Module.finBasis F E
  let g := Function.update forms 0 ψ
  have hg₀ : g 0 = ψ := Function.update_self _ _ _
  have hg (k : ℕ) (hk : k ∈ Icc 1 n) : g k = forms k :=
    Function.update_of_ne (Nat.ne_of_gt (mem_Icc.mp hk).1) _ _
  have hnz (k : ℕ) (hk : k ≤ n) : x (g k) ≠ 0 := by
    by_cases hk₀ : k = 0
    · rwa [hk₀, hg₀]
    · have hkn := mem_Icc.mpr (show 1 ≤ k ∧ k ≤ n from ⟨Nat.pos_of_ne_zero hk₀, hk⟩)
      rw [hg _ hkn]
      exact hx k hkn
  let v := fun k => (1 : L) ⊗ₜ[F] (u k)
  have htransition (z : Module.Dual F E →ₗ[F] L) (k : ℕ) (hk : k ∈ Icc 1 n) :
      ⁅v k,liftGen b gen z⁆ = z (g k) • v (k-1) := by
    rw [hg k hk]
    exact lift_transition b gen z (forms k) (htr k hk)
  have hterminal (z : Module.Dual F E →ₗ[F] L) :
      (Module.Dual.baseChange L φ) ⁅v 0,liftGen b gen z⁆ = z (g 0) := by
    rw [hg₀]
    exact lift_terminal b gen z (u 0) φ
  have he := ratio_sum (liftGen b gen x) (liftGen b gen y) v (Module.Dual.baseChange L φ)
    (fun k => x (g k)) (fun k => y (g k)) n hnz (htransition x) (htransition y)
    (hterminal x) (hterminal y)
    (lift_vanish (u n) φ (W (n+1)) hkill (lift_chain_mem b gen x y W h1 hstep n))
  rw [hg₀] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro k hk
  rw [hg k hk]


section KernelCount

variable {p r : ℕ} [Fact p.Prime] {E : Type*} [AddCommGroup E]
  [Module (ZMod p) E] [Module.Finite (ZMod p) E]
  [LieAlgebra (ZMod p) G] [Module.Finite (ZMod p) G]

/-- The distinct-kernel bound, using only the original Lie algebra over
the prime field. Both extension fields used in the proof are canonical
rational function fields, and the test functionals are constructed from
the two dimension bounds. -/
theorem card_kernels (hp : Odd p) (gen : E →ₗ[ZMod p] G)
    (W : ℕ → Submodule (ZMod p) G) (u : ℕ → G)
    (forms : ℕ → Module.Dual (ZMod p) E) (bad : Finset ℕ)
    (h1 : ∀ e, gen e ∈ W 1)
    (hstep : ∀ i, 0 < i → ∀ w ∈ W i, ∀ e, ⁅w,gen e⁆ ∈ W (i+1))
    (hD : 2 ≤ Module.finrank (ZMod p)
      (LinearMap.range ((bracketMap (ZMod p) (u 0)).comp gen)))
    (hW : ∀ n, 0 < n → n < p ^ r → n ∉ bad → Module.finrank (ZMod p) (W (n+1)) ≤ 1)
    (hne : ∀ k ∈ Ico 1 (p ^ r), forms k ≠ 0)
    (htr : ∀ k ∈ Ico 1 (p ^ r), ∀ e, ⁅u k,gen e⁆ = forms k e • u (k-1)) :
    ((Ico 1 (p ^ r)).image fun k => LinearMap.ker (forms k)).card ≤
      Digits.bound r bad.card := by
  let K := RatFunc (ZMod p)
  let L := RatFunc K
  have : Infinite K := Algebra.Transcendental.infinite (ZMod p) K
  have ht : Transcendental K (RatFunc.X : L) := RatFunc.transcendental_X
  refine Digits.card_kernels (r := r) hp ht forms bad hne ?_
  intro n hn hnr hnb
  obtain ⟨ψ,hψ,he⟩ := rational_identity L gen W u forms n h1 hstep hD
    (hW n hn hnr hnb) (fun k hk => htr k (mem_Ico.mpr
      ⟨(mem_Icc.mp hk).1, lt_of_le_of_lt (mem_Icc.mp hk).2 hnr⟩))
  refine ⟨ψ,hψ,?_⟩
  intro x y hx₀ hx
  refine Eq.trans ?_ (he x y hx₀ hx)
  apply sum_congr rfl
  intro k _
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]

end KernelCount


section Grades

variable {E : Type*} [AddCommGroup E] [Module F E]

/-- Successive grades are spanned by brackets with the degree-one generators.
The statement only uses the positive grades. -/
structure Generated (gen : E →ₗ[F] G) (W : ℕ → Submodule F G) : Prop where
  first : ∀ e, gen e ∈ W 1
  next : ∀ i, 0 < i → W (i+1) =
    Submodule.span F {z | ∃ w ∈ W i, ∃ e, ⁅w,gen e⁆ = z}

variable {gen : E →ₗ[F] G} {W : ℕ → Submodule F G}

lemma Generated.step (h : Generated gen W) (i : ℕ) (hi : 0 < i) (w : G)
    (hw : w ∈ W i) (e : E) : ⁅w,gen e⁆ ∈ W (i+1) := by
  rw [h.next i hi]
  exact Submodule.subset_span ⟨w,hw,e,rfl⟩

lemma exists_generator {U : Submodule F G} (hd : Module.finrank F U = 1) :
    ∃ u : G, u ≠ 0 ∧ U = Submodule.span F {u} := by
  obtain ⟨v, hv, _⟩ := finrank_eq_one_iff'.mp hd
  have hn : (v : G) ≠ 0 := fun h => hv (Subtype.ext h)
  exact ⟨v, hn, eq_span_singleton_of_mem_of_finrank_eq_one hd v.property hn⟩

lemma Generated.range_eq (h : Generated gen W) {i : ℕ} (hi : 0 < i)
    {v : G} (hv : W i = Submodule.span F {v}) :
    LinearMap.range ((bracketMap F v).comp gen) = W (i+1) := by
  apply le_antisymm
  · rintro _ ⟨e,rfl⟩
    exact h.step i hi v (by rw [hv]; exact Submodule.mem_span_singleton_self _) e
  · rw [h.next i hi]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,e,rfl⟩
    rw [hv] at hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨c • e, ?_⟩
    change ⁅v,gen (c • e)⁆ = ⁅c • v,gen e⁆
    rw [map_smul, smul_lie, lie_smul]

/-- The kernel defined by the whole grade, independent of any choice of
generator of that grade. -/
def gradeKernel (gen : E →ₗ[F] G) (U : Submodule F G) : Submodule F E :=
  ⨅ v : U, LinearMap.ker ((bracketMap F v.val).comp gen)

lemma mem_gradeKernel {U : Submodule F G} {e : E} :
    e ∈ gradeKernel gen U ↔ ∀ v ∈ U, ⁅v,gen e⁆ = 0 := by
  rw [gradeKernel, Submodule.mem_iInf]
  exact ⟨fun h v hv => h ⟨v,hv⟩, fun h v => h v.val v.property⟩

lemma gradeKernel_eq {U : Submodule F G} {v : G} (hv : U = Submodule.span F {v}) :
    gradeKernel gen U = LinearMap.ker ((bracketMap F v).comp gen) := by
  ext e
  rw [mem_gradeKernel, hv, LinearMap.mem_ker]
  change (∀ w ∈ Submodule.span F {v}, ⁅w,gen e⁆ = 0) ↔ ⁅v,gen e⁆ = 0
  constructor
  · exact fun h => h v (Submodule.mem_span_singleton_self _)
  · intro h w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [smul_lie, h, smul_zero]

lemma transition_form (D : E →ₗ[F] G) {v : G} (hv : v ≠ 0)
    (hD : LinearMap.range D = Submodule.span F {v}) :
    ∃ f : Module.Dual F E, f ≠ 0 ∧ LinearMap.ker D = LinearMap.ker f ∧
      ∀ e, D e = f e • v := by
  obtain ⟨φ,hφ,_⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule F G))
    (show v ∉ (⊥ : Submodule F G) by simpa using hv)
  let f : Module.Dual F E := (φ v)⁻¹ • φ.comp D
  have he (e : E) : D e = f e • v := by
    have hm := LinearMap.mem_range_self D e
    rw [hD] at hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    change D e = ((φ v)⁻¹ * φ (D e)) • v
    rw [← hc, map_smul, smul_eq_mul, mul_comm c, inv_mul_cancel_left₀ hφ]
  refine ⟨f, ?_, ?_, he⟩
  · have hm : v ∈ LinearMap.range D := by
      rw [hD]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨e, hde⟩ := hm
    intro h0
    exact hv (by rw [← hde, he, h0, LinearMap.zero_apply, zero_smul])
  · ext e
    simp [LinearMap.mem_ker, he e, hv]

end Grades


open scoped Classical

/-- The intrinsic form of the backwards kernel bound. All grades from
j - p^r through j - 1 are lines. The last grade has dimension at least
two. The only exceptional rows are the n with grade n + 1 of dimension
at least two. No transition coefficients or test functionals are inputs. -/
theorem grade_kernel_bound {p r j : ℕ} [Fact p.Prime]
    {E : Type*} [AddCommGroup E] [Module (ZMod p) E] [Module.Finite (ZMod p) E]
    [LieAlgebra (ZMod p) G] [Module.Finite (ZMod p) G]
    (hp : Odd p) (gen : E →ₗ[ZMod p] G) (W : ℕ → Submodule (ZMod p) G)
    (hgen : Generated gen W) (hj : p ^ r < j)
    (hlines : ∀ i, j - p ^ r ≤ i → i < j → Module.finrank (ZMod p) (W i) = 1)
    (hwide : 2 ≤ Module.finrank (ZMod p) (W j)) :
    ((Ico 1 (p ^ r)).image fun k => gradeKernel gen (W (j-1-k))).card ≤
      Digits.bound r ((Ico 1 (p ^ r)).filter
        fun n => 2 ≤ Module.finrank (ZMod p) (W (n+1))).card := by
  have hpos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos _
  have hlines' (k : ℕ) (hk : k < p ^ r) :
      Module.finrank (ZMod p) (W (j-1-k)) = 1 := hlines _ (by omega) (by omega)
  choose! u hu hspan using fun k hk => exists_generator (hlines' k hk)
  have hrange (k : ℕ) (hk : k < p ^ r) :
      LinearMap.range ((bracketMap (ZMod p) (u k)).comp gen) = W (j-k) := by
    rw [hgen.range_eq (show 0 < j-1-k by omega) (hspan k hk)]
    rw [show j-1-k+1 = j-k by omega]
  have hD : 2 ≤ Module.finrank (ZMod p)
      (LinearMap.range ((bracketMap (ZMod p) (u 0)).comp gen)) := by
    rw [hrange 0 hpos, Nat.sub_zero]
    exact hwide
  have hforms (k : ℕ) (hk : k ∈ Ico 1 (p^r)) :
      ∃ f : Module.Dual (ZMod p) E, f ≠ 0 ∧
        gradeKernel gen (W (j-1-k)) = LinearMap.ker f ∧
        ∀ e, ⁅u k,gen e⁆ = f e • u (k-1) := by
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hk
    have hprev : k-1 < p ^ r := by omega
    have hline : LinearMap.range ((bracketMap (ZMod p) (u k)).comp gen) =
        Submodule.span (ZMod p) {u (k-1)} := by
      rw [hrange k hhi, show j-k = j-1-(k-1) by omega]
      exact hspan _ hprev
    obtain ⟨f,hf,hker,htr⟩ := transition_form _ (hu _ hprev) hline
    exact ⟨f, hf, (gradeKernel_eq (hspan k hhi)).trans hker, htr⟩
  choose! forms hne hk htr using hforms
  let bad := (Ico 1 (p ^ r)).filter fun n => 2 ≤ Module.finrank (ZMod p) (W (n+1))
  have hW : ∀ n, 0 < n → n < p ^ r → n ∉ bad → Module.finrank (ZMod p) (W (n+1)) ≤ 1 := by
    intro n hn hn' hnb
    by_contra! h
    exact hnb (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,h⟩)
  have he : ((Ico 1 (p ^ r)).image fun k => gradeKernel gen (W (j-1-k))) =
      ((Ico 1 (p ^ r)).image fun k => LinearMap.ker (forms k)) := image_congr hk
  rw [he]
  exact card_kernels hp gen W u forms bad hgen.first hgen.step hD hW hne htr

end Kourovka1489.Jacobi
