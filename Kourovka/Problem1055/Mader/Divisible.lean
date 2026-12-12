import Mader.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.SetTheory.Cardinal.Arithmetic

set_option autoImplicit false

universe u

namespace Mader

variable {A : Type u} [AddCommGroup A] {p : ℕ}

private theorem primary_baer (hp : p.Prime) (ha : Primary p A)
    (hd : ∀ a : A, ∃ b : A, p • b = a) : Module.Baer ℤ A := by
  have hs : ∀ n : ℕ, n ≠ 0 → ∀ a : A, ∃ b : A, n • b = a := by
    intro n
    induction n using Nat.recOnMul with
    | zero => exact fun h => (h rfl).elim
    | one => exact fun _ a => ⟨a, one_smul ℕ a⟩
    | prime q hq =>
      intro _ a
      by_cases e : q = p
      · subst q
        exact hd a
      obtain ⟨k, hk⟩ := ha a
      have hc := ((Nat.coprime_primes hq hp).mpr e).pow_right k
      have hb := Nat.gcd_eq_gcd_ab q (p ^ k)
      rw [hc.gcd_eq_one, Nat.cast_one] at hb
      refine ⟨Nat.gcdA q (p ^ k) • a, ?_⟩
      have hx := congrArg (fun z : ℤ => z • a) hb
      rw [one_smul, add_smul, mul_smul, mul_comm (↑(p ^ k) : ℤ), mul_smul,
        natCast_zsmul, natCast_zsmul, hk, smul_zero, add_zero] at hx
      exact hx.symm
    | mul m n hm hn =>
      intro h a
      obtain ⟨b, hb⟩ := hm (left_ne_zero_of_mul h) a
      obtain ⟨c, hc⟩ := hn (right_ne_zero_of_mul h) b
      exact ⟨c, by rw [mul_smul, hc, hb]⟩
  let : DivisibleBy A ℕ := divisibleByOfSMulRightSurj A ℕ (fun {n} => hs n)
  let : DivisibleBy A ℤ := AddGroup.divisibleByIntOfDivisibleByNat A
  exact Module.Baer.of_divisible A

private theorem primary_finsupp (ha : Primary p A) : Primary p (ℕ →₀ A) := by
  intro f
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, smul_zero _⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [smul_add, pow_add, mul_smul _ _ y, hm, smul_zero, add_zero, mul_comm, mul_smul, hn, smul_zero]
  | single i x =>
    obtain ⟨m, hm⟩ := ha x
    exact ⟨m, by rw [Finsupp.smul_single, hm, Finsupp.single_zero]⟩

private theorem div_finsupp (hd : ∀ a : A, ∃ b : A, p • b = a) :
    ∀ a : ℕ →₀ A, ∃ b : ℕ →₀ A, p • b = a := by
  intro f
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, smul_zero _⟩
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [smul_add, hv, hw]⟩
  | single i x =>
    obtain ⟨v, hv⟩ := hd x
    exact ⟨Finsupp.single i v, by rw [Finsupp.smul_single, hv]⟩

/-- An infinite elementary abelian group absorbs a countable direct sum of copies. -/
private theorem absorb_finite_field (K : Type) [Field K] [Finite K] [Module K A] [Infinite A] :
    ∃ f : (ℕ →₀ A) →+ A, Function.Injective f := by
  classical
  let κ : Type u := Module.Free.ChooseBasisIndex K A
  let b : Module.Basis κ K A := Module.Free.chooseBasis _ _
  have : Infinite κ := by
    refine ⟨fun hf => ?_⟩
    have : Finite κ := hf
    have : Finite A := Finite.of_injective b.equivFun b.equivFun.injective
    exact not_finite A
  have hc : Cardinal.mk (ℕ × κ) = Cardinal.mk κ := by
    simp [Cardinal.mk_prod]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let b' : Module.Basis (Σ _ : ℕ, κ) K (ℕ →₀ A) := Finsupp.basis (fun _ => b)
  let f := b'.equiv b ((Equiv.sigmaEquivProd ℕ κ).trans e)
  exact ⟨f.toLinearMap.toAddMonoidHom, f.injective⟩

private theorem injective_of_socle {B : Type u} [AddCommGroup B] (ha : Primary p A)
    (f : A →+ B) (hs : ∀ a : A, p • a = 0 → f a = 0 → a = 0) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro a h
  obtain ⟨k, hk⟩ := ha a
  induction k generalizing a with
  | zero => simpa using hk
  | succ k ih =>
    apply hs a _ h
    apply ih
    · rw [map_nsmul, h, smul_zero]
    · rwa [pow_succ, mul_smul] at hk

/-- Extend the socle embedding using divisibility and detect its kernel on p-torsion. -/
private theorem embed_copies (hp : p.Prime) (ha : Primary p A)
    (hb : Module.Baer ℤ A) (hi : Set.Infinite {a : A | p • a = 0}) :
    ∃ f : (ℕ →₀ A) →+ A, Function.Injective f := by
  classical
  let S : AddSubgroup A := {
    carrier := {a | p • a = 0}
    zero_mem' := smul_zero _
    add_mem' := fun {a b} ha hb => by
      change p • a = 0 at ha
      change p • b = 0 at hb
      change p • (a + b) = 0
      rw [smul_add, ha, hb, zero_add]
    neg_mem' := fun {a} ha => by
      change p • a = 0 at ha
      change p • (-a) = 0
      rw [smul_neg, ha, neg_zero] }
  have : Infinite S := hi.to_subtype
  have : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) S := AddCommGroup.zmodModule
    (fun a : S => Subtype.ext (show p • (a : A) = 0 from a.property))
  obtain ⟨f, hf⟩ := absorb_finite_field (A := S) (ZMod p)
  let i : (ℕ →₀ S) →+ (ℕ →₀ A) := Finsupp.mapRange.addMonoidHom S.subtype
  have hi' : Function.Injective i := Finsupp.mapRange_injective S.subtype
    (map_zero _) Subtype.val_injective
  obtain ⟨g, hg⟩ := hb.extension_property_addMonoidHom i hi' (S.subtype.comp f)
  refine ⟨g, injective_of_socle (primary_finsupp ha) g ?_⟩
  intro x hx gx
  have hx' (n : ℕ) : x n ∈ S := by
    change p • x n = 0
    rw [← Finsupp.smul_apply, hx]
    rfl
  let y : ℕ →₀ S := {
    support := x.support
    toFun := fun n => ⟨x n, hx' n⟩
    mem_support_toFun := fun n => by
      rw [Finsupp.mem_support_iff]
      exact not_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩ }
  have hxy : i y = x := by
    apply Finsupp.ext
    intro n
    rfl
  have hfy : f y = 0 := by
    apply Subtype.ext
    change (S.subtype.comp f) y = 0
    rw [← hg, AddMonoidHom.comp_apply, hxy, gx]
  have hy : y = 0 := hf (by rw [hfy, map_zero])
  rw [← hxy, hy, map_zero]

/-- Independent coordinate projections force one output to have infinite support. -/
private theorem no_finsupp_output {B : Type u} [AddCommGroup B]
    (g : (ℕ →₀ B) →+ A) (r : A →+ (ℕ →₀ B))
    (hr : ∀ z, r (g z) = z) (b : B) (hb : b ≠ 0)
    (h : Map A) (he : Equivariant h)
    (ht : ∀ n, ∃ t, Tail n t ∧ h t = g (Finsupp.single n b)) : False := by
  classical
  choose t ht' hh using ht
  let q (i : ℕ) : Op A := g.comp ((Finsupp.singleAddHom i).comp
    ((Finsupp.applyAddHom i).comp r))
  have hq (i : ℕ) (x : A) : q i x = g (Finsupp.single i (r x i)) := rfl
  have ho (i j : ℕ) (x : A) : q i (q j x) = if j = i then q i x else 0 := by
    rw [hq, hq j, hr, Finsupp.single_apply]
    split
    · rename_i e
      subst j
      exact (hq i x).symm
    · rw [Finsupp.single_zero, map_zero]
  let u : Seq A := fun k => ∑ j ∈ Finset.range (k+1), (q j).comp (t j k)
  have hu (i : ℕ) : (fun k => (q i).comp (u k)) = (fun k => (q i).comp (t i k)) := by
    funext k
    apply AddMonoidHom.ext
    intro x
    change q i ((∑ j ∈ Finset.range (k+1), (q j).comp (t j k)) x) = q i (t i k x)
    rw [AddMonoidHom.finsetSum_apply, map_sum]
    simp only [AddMonoidHom.comp_apply, ho, Finset.sum_ite_eq', Finset.mem_range]
    split
    · rfl
    · rename_i e
      rw [ht' i k (Nat.lt_of_not_ge (fun hki => e (Nat.lt_succ_of_le hki)))]
      simp
  obtain ⟨i, hi⟩ := (r (h u)).support.exists_notMem
  have hz : r (h u) i = 0 := by simpa using hi
  have hx : q i (h u) = q i (g (Finsupp.single i b)) := by
    rw [← he, hu, he, hh]
  rw [hq, hz, Finsupp.single_zero, map_zero, hq, hr, Finsupp.single_eq_same] at hx
  have hy := congrArg r hx
  rw [map_zero, hr] at hy
  exact hb (by simpa using (DFunLike.congr_fun hy i).symm)

theorem infinite_divisible (hp : p.Prime) (ha : Primary p A)
    (D : AddSubgroup A) (hd : ∀ a ∈ D, ∃ b ∈ D, p • b = a)
    (hi : Set.Infinite {a : A | a ∈ D ∧ p • a = 0})
    (h : Map A) (he : Equivariant h)
    (ht : ∀ n, ∀ a ∈ D, ∃ t, Tail n t ∧ h t = a) : False := by
  have haD : Primary p D := by
    intro x
    obtain ⟨n, hn⟩ := ha x
    exact ⟨n, Subtype.ext hn⟩
  have hdD (x : D) : ∃ y : D, p • y = x := by
    obtain ⟨y, hy, hxy⟩ := hd x x.property
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  have hiD : Set.Infinite {x : D | p • x = 0} := by
    intro hf
    apply hi
    refine (hf.image (fun x : D => (x : A))).subset ?_
    exact fun a ha => ⟨⟨a, ha.1⟩, Subtype.ext ha.2, rfl⟩
  obtain ⟨d, _, hne⟩ := hiD.exists_notMem_finite (Set.finite_singleton (0 : D))
  obtain ⟨f, hf⟩ := embed_copies hp haD (primary_baer hp haD hdD) hiD
  let g : (ℕ →₀ D) →+ A := D.subtype.comp f
  have hg : Function.Injective g := Subtype.val_injective.comp hf
  have hb := primary_baer hp (primary_finsupp haD) (div_finsupp hdD)
  obtain ⟨r, hr⟩ := hb.extension_property_addMonoidHom g hg (AddMonoidHom.id _)
  apply no_finsupp_output g r (fun z => DFunLike.congr_fun hr z) d hne h he
  intro i
  exact ht i _ (f (Finsupp.single i d)).property

end Mader
