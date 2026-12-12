import K1616.Interface
import K1616.Automaton

/-! A long middle word retains one whole matrix identity. -/
noncomputable section
open scoped Pointwise
namespace K1616.Cut

lemma splitPoly (p : Poly) : p = ∑ w ∈ p.coeff.support, p.coeff w • mon w := by
  simpa only [Finsupp.sum, mon, MonoidAlgebra.smul_single, smul_eq_mul, mul_one] using
    (MonoidAlgebra.sum_coeff_single p).symm

lemma mon_mul (a b : Word) : mon a * mon b = mon (a*b) := by simp [mon]

lemma pair_zero (q : Poly) : pair 0 q = 0 := by simp [pair]
lemma pair_mon (w : Word) (q : Poly) : pair (mon w) q = q.coeff w := by
  simp [pair, mon]
lemma pair_add (a b q : Poly) : pair (a+b) q = pair a q + pair b q := by
  unfold pair
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => zero_mul _)
    (fun _ _ _ => add_mul ..)]
lemma pair_smul (c : ℚ) (a q : Poly) : pair (c • a) q = c * pair a q := by
  unfold pair
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (fun _ => zero_mul _),
    Finsupp.mul_sum]
  simp only [mul_assoc]

lemma pair_sum {ι : Type} (s : Finset ι) (f : ι → Poly) (q : Poly) :
    pair (∑ i ∈ s, f i) q = ∑ i ∈ s, pair (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pair_add, ih]

lemma short_pow (f : Poly) (hf : f.coeff 1 = 0) (n : ℕ) (w : Word)
    (hw : (f^n).coeff w ≠ 0) : n ≤ w.length := by
  classical
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rw [pow_succ] at hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp
      (MonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.mpr hw))
    have ha' := ih a (Finsupp.mem_support_iff.mp ha)
    have hb' : b.length ≠ 0 := by
      intro he
      rw [FreeMonoid.length_eq_zero.mp he] at hb
      exact Finsupp.mem_support_iff.mp hb hf
    rw [FreeMonoid.length_mul]
    omega

lemma context {u v w : Word} {q : Poly} (hw : (mon u * q * mon v).coeff w ≠ 0) :
    ∃ t : Word, w = u * t * v ∧ q.coeff t ≠ 0 := by
  classical
  by_cases hv : ∃ t, t * v = w
  · obtain ⟨t, rfl⟩ := hv
    simp only [mon, MonoidAlgebra.coeff_mul_single_mul, mul_one] at hw
    by_cases hu : ∃ s, u * s = t
    · obtain ⟨s, rfl⟩ := hu
      exact ⟨s, rfl, by simpa using hw⟩
    · exact (hw (MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ (not_exists.mp hu))).elim
  · exact (hw (MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ (not_exists.mp hv))).elim

lemma prefix_of {a u b v : Word} (h : a*b = u*v) (hl : u.length ≤ a.length) :
    ∃ x : Word, a = u*x := by
  have hm := congrArg FreeMonoid.toList h
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul] at hm
  rcases List.append_eq_append_iff.mp hm with ⟨s,hs,_⟩ | ⟨s,hs,_⟩
  · change u.toList.length ≤ a.toList.length at hl
    rw [hs, List.length_append] at hl
    have hz : s = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨1, by rw [mul_one]; apply FreeMonoid.toList.injective; simp [hs,hz]⟩
  · exact ⟨FreeMonoid.ofList s, by apply FreeMonoid.toList.injective; simpa using hs⟩

lemma suffix_of {a u b v : Word} (h : a*b = u*v) (hl : v.length ≤ b.length) :
    ∃ x : Word, b = x*v := by
  have hm := congrArg FreeMonoid.reverse h
  rw [FreeMonoid.reverse_mul, FreeMonoid.reverse_mul] at hm
  obtain ⟨x,hx⟩ := prefix_of hm (by simpa using hl)
  exact ⟨x.reverse, by simpa [FreeMonoid.reverse_mul] using congrArg FreeMonoid.reverse hx⟩

/-- A functional extracting the coefficient of a fixed power at the return state. -/
lemma vanish_PI {d : ℕ} {p f : Poly} (hp : PI d p)
    (M : Bool → Mat d) (i : Fin d)
    (hm : ∀ (w : Word) (n : ℕ), ((FreeMonoid.lift M w) i i).coeff n = (f ^ n).coeff w)
    (n : ℕ) (a b : Word) : pair (mon a * p * mon b) (f^n) = 0 := by
  let E := MonoidAlgebra.lift ℚ (Mat d) Word (FreeMonoid.lift M)
  have h0 : E p = 0 := by rw [show E p = _ from MonoidAlgebra.lift_apply _ _]; exact hp M
  have h1 : E (mon a * p * mon b) = 0 := by rw [map_mul, map_mul, h0, mul_zero, zero_mul]
  have h := congrArg (fun m : Mat d => (m i i).coeff n) h1
  simpa only [E, MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply,
    Polynomial.finsetSum_coeff, Polynomial.coeff_smul, hm, smul_eq_mul, Matrix.zero_apply,
    Polynomial.coeff_zero, pair] using h

lemma shift (p q : Poly) (u v a b : Word) :
    pair (mon (u*a) * p * mon (b*v)) (mon u * q * mon v) = pair (mon a * p * mon b) q := by
  rw [splitPoly p]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, pair_sum,
    pair_smul, mon_mul, pair_mon]
  apply Finset.sum_congr rfl
  intro w _
  rw [show u*a*w*(b*v) = u*(a*w*b)*v by simp only [mul_assoc]]
  simp [mon]

lemma short_pair {p q : Poly} {u v : Word}
    (h : ∀ w : Word, p.coeff w ≠ 0 → (mon u * q * mon v).coeff w = 0) :
    pair p (mon u * q * mon v) = 0 := by
  unfold pair Finsupp.sum
  apply Finset.sum_eq_zero
  intro w hw
  simp only [h w (Finsupp.mem_support_iff.mp hw), mul_zero]

/-- The coefficient of the tested word can only be nonzero when the outer
contexts fit on either side of the captured identity. -/
lemma capture {p q : Poly} {u v a b : Word} {L : ℕ} (hp : Homog L p)
    (hv : ∀ x y, pair (mon x * p * mon y) q = 0)
    (hq : ∀ t, q.coeff t ≠ 0 → 2*L+1 ≤ t.length)
    (ha : u.length ≤ a.length) (ha' : a.length ≤ u.length+L) :
    pair (mon a * p * mon b) (mon u * q * mon v) = 0 := by
  by_cases he : ∃ w, (mon a * p * mon b).coeff w ≠ 0 ∧ (mon u * q * mon v).coeff w ≠ 0
  · obtain ⟨w,hw,hw'⟩ := he
    obtain ⟨s,hs,hn⟩ := context hw
    obtain ⟨t,ht,hn'⟩ := context hw'
    have eq := hs.symm.trans ht
    have hs' : s.length = L := hp _ hn
    have ht' := hq _ hn'
    have el := congrArg FreeMonoid.length eq
    simp only [FreeMonoid.length_mul] at el
    obtain ⟨y,rfl⟩ := suffix_of eq (by omega)
    rw [mul_assoc a s, mul_assoc u t] at eq
    obtain ⟨x,rfl⟩ := prefix_of eq ha
    rw [shift, hv]
  · apply short_pair
    intro w hw
    exact by_contra fun hw' => he ⟨w,hw,hw'⟩

/-- Linear combinations of h c₁ h ... cₙ h. -/
inductive Blocks (h : Poly) : Poly → Prop
  | base : Blocks h h
  | cons (c : Bool) {p : Poly} : Blocks h p → Blocks h (h * mon (FreeMonoid.of c) * p)
  | zero : Blocks h 0
  | add {p q : Poly} : Blocks h p → Blocks h q → Blocks h (p+q)
  | smul (r : ℚ) {p : Poly} : Blocks h p → Blocks h (r • p)

namespace Blocks
variable {h p q : Poly}
lemma join (hp : Blocks h p) (c : Bool) (hq : Blocks h q) :
    Blocks h (p * mon (FreeMonoid.of c) * q) := by
  induction hp with
  | base => exact cons c hq
  | cons b _ ih =>
    rw [mul_assoc (h * _) _ _, mul_assoc (h * _) _ _]
    exact cons b ih
  | zero => simp only [zero_mul]; exact zero
  | add _ _ i j => rw [add_mul, add_mul]; exact add i j
  | smul a _ i => rw [smul_mul_assoc, smul_mul_assoc]; exact smul a i

lemma nested (hp : Blocks h p) (H : Poly) : Blocks h (expand p H) := by
  unfold expand
  induction H using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul]; exact zero
  | add a b i j => rw [map_add, add_mul]; exact add i j
  | single w r =>
    rw [subst, MonoidAlgebra.lift_single, smul_mul_assoc]
    apply smul
    induction w using FreeMonoid.inductionOn' with
    | one => rw [map_one, one_mul]; exact hp
    | of_mul c w ih =>
      rw [map_mul, FreeMonoid.lift_eval_of, mul_assoc (p * _)]
      exact join hp c ih

lemma vanishes {L : ℕ} (hp : Blocks h p) (hh : Homog L h)
    (hv : ∀ x y, pair (mon x * h * mon y) q = 0)
    (hq : ∀ t, q.coeff t ≠ 0 → 2*L+1 ≤ t.length)
    (u v a : Word) (ha : a.length ≤ u.length+L) :
    pair (mon a * p) (mon u * q * mon v) = 0 := by
  induction hp generalizing a with
  | base =>
    apply short_pair
    intro w hw
    obtain ⟨s,hs,hs'⟩ := context (u := a) (v := 1) (q := h) (w := w)
      (by simpa [show mon 1 = 1 from rfl] using hw)
    have hl : s.length = L := hh s hs'
    by_contra hne
    obtain ⟨t,ht,ht'⟩ := context hne
    have htl := hq _ ht'
    have he := congrArg FreeMonoid.length (hs.symm.trans ht)
    simp only [FreeMonoid.length_mul, FreeMonoid.length_one] at he
    omega
  | @cons c p _ ih =>
    by_cases he : u.length ≤ a.length
    · rw [mul_assoc h, ← mul_assoc, splitPoly (mon (FreeMonoid.of c) * p)]
      rw [Finset.mul_sum, pair_sum]
      apply Finset.sum_eq_zero
      intro b _
      rw [mul_smul_comm, pair_smul, capture hh hv hq he ha, mul_zero]
    · rw [← mul_assoc, ← mul_assoc, splitPoly h, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_mul, pair_sum]
      apply Finset.sum_eq_zero
      intro w hw
      have hw' : w.length = L := hh _ (Finsupp.mem_support_iff.mp hw)
      rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, pair_smul, mon_mul, mon_mul,
        ih _ (by simp only [FreeMonoid.length_mul, FreeMonoid.length_of]; omega), mul_zero]
  | zero => rw [mul_zero, pair_zero]
  | add _ _ i j => rw [mul_add, pair_add, i a ha, j a ha, add_zero]
  | smul c _ i => rw [mul_smul_comm, pair_smul, i a ha, mul_zero]

end Blocks
end K1616.Cut

