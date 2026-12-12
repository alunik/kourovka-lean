import K1616.Interface

/-!
Insertion of copies of a homogeneous polynomial between and around the
letters of another. A folded target has prescribed cuts, so only its
folded word of separators can contribute to its coefficient.
-/

noncomputable section
namespace K1616
namespace Expansion

private def piece (p : Poly) (w : Word) : Poly :=
  FreeMonoid.lift (fun b : Bool => p * mon (FreeMonoid.of b)) w * p

private lemma piece_mul (p : Poly) (u v : Word) (b : Bool) :
    piece p (u * FreeMonoid.of b * v) =
      piece p u * mon (FreeMonoid.of b) * piece p v := by
  simp only [piece, map_mul, FreeMonoid.lift_eval_of, mul_assoc]

private lemma unique_cut {a b u v : Word} (e : a*b = u*v)
    (hl : a.toList.length = u.toList.length) : a = u ∧ b = v := by
  have ht := congrArg (fun z : Word => z.toList) e
  simp only [FreeMonoid.toList_mul] at ht
  obtain ⟨ha,hb⟩ := List.append_inj ht hl
  exact ⟨FreeMonoid.toList.injective ha, FreeMonoid.toList.injective hb⟩

private lemma hom_mul {m n : ℕ} {p q : Poly} (hp : Homog m p) (hq : Homog n q) :
    Homog (m+n) (p*q) := by
  classical
  intro z hz
  simp only [MonoidAlgebra.coeff_mul, Finsupp.sum] at hz
  obtain ⟨u,hu,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨v,hv,e'⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  by_cases eq : u*v = z
  · rw [← eq, FreeMonoid.toList_mul, List.length_append,
      hp u (Finsupp.mem_support_iff.mp hu), hq v (Finsupp.mem_support_iff.mp hv)]
  · simp [eq] at e'

private lemma hom_letter (b : Bool) : Homog 1 (mon (FreeMonoid.of b)) := by
  intro w hw
  by_cases h : FreeMonoid.of b = w
  · rw [← h]; rfl
  · simp [mon, h] at hw

private lemma mul_coeff {m : ℕ} {p : Poly} (hp : Homog m p) (q : Poly)
    (u v : Word) (hu : u.toList.length = m) :
    (p*q).coeff (u*v) = p.coeff u * q.coeff v := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_eq_single u]
  · rw [Finsupp.sum_eq_single v]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a ha hne
    unfold Finsupp.sum
    refine Finset.sum_eq_zero fun b _ => ?_
    have ne : a*b ≠ u*v := fun e => hne (unique_cut e ((hp a ha).trans hu.symm)).1
    simp [ne]
  · simp

private lemma middle (w : Word) (m : ℕ) (h : w.toList.length = m+1+m) :
    ∃ (u : Word) (b : Bool) (v : Word),
      u.toList.length = m ∧ v.toList.length = m ∧ w = u * FreeMonoid.of b * v := by
  have hl : m < w.toList.length := by omega
  refine ⟨FreeMonoid.ofList (w.toList.take m), w.toList[m],
    FreeMonoid.ofList (w.toList.drop (m+1)), ?_, ?_, ?_⟩
  · rw [FreeMonoid.toList_ofList, List.length_take]; omega
  · rw [FreeMonoid.toList_ofList, List.length_drop]; omega
  · apply FreeMonoid.toList.injective
    rw [mul_assoc, FreeMonoid.toList_mul, FreeMonoid.toList_of_mul,
      FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
      ← List.drop_eq_getElem_cons hl, List.take_append_drop]

private lemma len_rec (k : ℕ) : 2^(k+1)-1 = (2^k-1)+1+(2^k-1) := by
  have : 0 < 2^k := by positivity
  rw [pow_succ]
  omega

private lemma folded_length (n : ℕ) (c : Bool) :
    (foldW n c).toList.length = 2^n - 1 := by
  induction n generalizing c with
  | zero => simp [foldW]
  | succ n ih =>
    rw [foldW, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
      List.length_append, List.length_append, ih, ih, len_rec]
    rfl

open scoped Classical in
private lemma piece_lit {n : ℕ} {p : Poly} (hp : lit n p) (k : ℕ) (w : Word)
    (hw : w.toList.length = 2^k-1) :
    Homog (2^(n+k)-1) (piece p w) ∧ ∀ c,
      (piece p w).coeff (foldW (n+k) c) = if w = foldW k c then 1 else 0 := by
  classical
  induction k generalizing w with
  | zero =>
    have e : w = 1 := FreeMonoid.length_eq_zero.mp (by simpa [FreeMonoid.length] using hw)
    subst w
    simpa [lit, piece, foldW] using hp
  | succ k ih =>
    rw [len_rec] at hw
    obtain ⟨u,b,v,hu,hv,rfl⟩ := middle w (2^k-1) hw
    obtain ⟨hpu,cu⟩ := ih u hu
    obtain ⟨hpv,cv⟩ := ih v hv
    rw [piece_mul, Nat.add_succ]
    have hc := hom_mul hpu (hom_letter b)
    constructor
    · rw [len_rec]
      exact hom_mul hc hpv
    · intro c
      have wEq : u * FreeMonoid.of b * v = foldW k false * FreeMonoid.of c * foldW k true ↔
          u = foldW k false ∧ b = c ∧ v = foldW k true := by
        constructor
        · intro e
          rw [mul_assoc, mul_assoc] at e
          obtain ⟨eu,ev⟩ := unique_cut e (hu.trans (folded_length k false).symm)
          obtain ⟨eb,ev'⟩ := unique_cut ev (by rfl)
          exact ⟨eu,FreeMonoid.of_injective eb,ev'⟩
        · rintro ⟨rfl,rfl,rfl⟩
          rfl
      simp only [foldW]
      rw [mul_coeff hc (piece p v) _ _ (by
          rw [FreeMonoid.toList_mul, List.length_append, folded_length]; rfl),
        mul_coeff hpu (mon (FreeMonoid.of b)) _ _ (folded_length _ _), cu, cv]
      by_cases hu' : u = foldW k false <;> by_cases hb' : b = c <;>
        by_cases hv' : v = foldW k true <;>
        simp only [wEq, mon, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          FreeMonoid.of_injective.eq_iff] <;> simp [hu', hb', hv']

private lemma expand_coeff (p H : Poly) (z : Word) :
    (expand p H).coeff z =
      ∑ w ∈ H.coeff.support, H.coeff w * (piece p w).coeff z := by
  unfold expand subst
  rw [MonoidAlgebra.lift_apply, Finsupp.sum, Finset.sum_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [smul_mul_assoc]
  simp [piece]

end Expansion

open Expansion

theorem lit_expand {n k : ℕ} {p H : Poly} (hp : lit n p) (hH : lit k H) :
    lit (n+k) (expand p H) := by
  classical
  constructor
  · intro z hz
    rw [expand_coeff] at hz
    obtain ⟨w,hw,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    apply (piece_lit hp k w (hH.1 _ (Finsupp.mem_support_iff.mp hw))).1 z
    exact fun h => hn (by rw [h,mul_zero])
  · intro c
    rw [expand_coeff, Finset.sum_eq_single (foldW k c)]
    · rw [hH.2 c, (piece_lit hp k _ (folded_length k c)).2 c]
      simp
    · intro w hw hn
      rw [(piece_lit hp k w (hH.1 _ (Finsupp.mem_support_iff.mp hw))).2 c, ite_eq_right hn,
        mul_zero]
    · intro hn
      exfalso
      apply hn
      rw [Finsupp.mem_support_iff, hH.2 c]
      exact one_ne_zero

theorem pi_expand {p H : Poly} {d : ℕ} (hH : PI d H) : PI d (expand p H) := by
  intro a
  let F := MonoidAlgebra.lift ℚ (Mat d) Word (FreeMonoid.lift a)
  let b : Bool → Mat d := fun c => F (p * mon (FreeMonoid.of c))
  have he : F.comp (subst p) = MonoidAlgebra.lift ℚ (Mat d) Word (FreeMonoid.lift b) := by
    rw [MonoidAlgebra.lift_unique' (F.comp (subst p))]
    apply congrArg (MonoidAlgebra.lift ℚ (Mat d) Word)
    apply FreeMonoid.hom_eq
    intro x
    change F (subst p (MonoidAlgebra.single (FreeMonoid.of x) 1)) = _
    rw [subst, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of,
      FreeMonoid.lift_eval_of]
  rw [← MonoidAlgebra.lift_apply (R := ℚ) (FreeMonoid.lift a) (expand p H)]
  change F (subst p H * p) = 0
  rw [map_mul]
  change (F.comp (subst p)) H * F p = 0
  rw [he, MonoidAlgebra.lift_apply, hH b, zero_mul]

end K1616
