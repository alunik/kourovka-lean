import Selectors
import Primes
import Order
import Roots
import Graph

/-!
# Kourovka 16.47

A torsion-free abelian group need not admit a translation-invariant
Archimedean lattice order. The Archimedean property used below is the
bounded-multiples condition for lattice-ordered groups.
-/

set_option autoImplicit false
noncomputable section
namespace Conrad

-- Keep the arbitrary proposed lattice order distinct from the ambient pointwise order.
attribute [-instance] Finsupp.instLE Finsupp.preorder Finsupp.partialorder
  Finsupp.semilatticeInf Finsupp.semilatticeSup Finsupp.lattice

variable {I : Type} {T : J → V I →ₗ[ℚ] V I} {G : AddSubgroup (E I)}

private theorem first_nonzero [Lattice G] {x : G} (hx : x.val.2 = 0) (hp : 0 < x) :
    x.val.1 ≠ 0 := by
  intro h
  exact hp.ne' (Subtype.ext (Prod.ext h hx))

/-- Use an auxiliary copy to read both disjoint directions in the same graph. -/
private theorem contradict_hit [Lattice G] [IsOrderedAddMonoid G]
    (arch : ∀ x y : G, (∀ n : ℕ, n • x ≤ y) → x ≤ 0)
    (st : Stable T G) (a b : G)
    (ha : a.val.2 = 0 ∧ 0 < a) (hb : b.val.2 = 0 ∧ 0 < b)
    (hd : a ⊓ b = 0) (hit : Hits T b.val.1 a.val.1) : False := by
  obtain ⟨j,k,hk,hkj⟩ := hit
  obtain ⟨m,hm,hw⟩ := st.2.1 j b.val.1
  let w : G := ⟨_,hw⟩
  let u : G := (m*k) • a
  let v : G := m • b
  have hu : 0 < u := nsmul_pos ha.2 (Nat.mul_pos hm hk).ne'
  have hv : 0 < v := nsmul_pos hb.2 hm.ne'
  have huv : u ⊓ v = 0 := multiples_inf a b ha.2.le hb.2.le hd _ _
  have hmod := (st.2.2 (fun x => |x|) (fun n x => abs_mul_nat x n)).2
  let F (s t : ℤ) := |w + s • u + t • v|
  have graphs (s t : ℤ) : OnGraph T j s t (F s t).val := by
    apply hmod
    refine ⟨m • b.val.1, ?_, ?_⟩
    · change Finsupp.single j (m • b.val.1) + s • ((m*k) • a.val.2) +
        t • (m • b.val.2) = _
      rw [ha.1, hb.1]
      simp
    · change (0 : V I) + s • ((m*k) • a.val.1) + t • (m • b.val.1) = _
      rw [map_nsmul, hkj, mul_smul, zero_add]
  have shifted (s t : ℤ) : F s t = F s 0 + F 0 t - F 0 0 := by
    simpa only [F, zero_smul, add_zero] using rectangle u v w hu.le hv.le huv s t
  apply quadratic arch u w hu
  intro n
  simpa only [F, zero_smul, add_zero] using graph_quadratic T j F graphs shifted n

private theorem obstruction [Lattice G] [IsOrderedAddMonoid G]
    (arch : ∀ x y : G, (∀ n : ℕ, n • x ≤ y) → x ≤ 0)
    (st : Stable T G)
    (big : ¬ ∃ f : I → Set (ℤ × ℕ), Function.Injective f)
    (covering : ∀ x y : V I, x ≠ 0 → y ≠ 0 → Hits T x y ∨ Hits T y x) :
    False := by
  have closed := (st.2.2 (fun x => |x|) (fun n x => abs_mul_nat x n)).1
  have pos := (st.2.2 (fun x => x⁺) (fun n x => pos_mul_nat x n)).1
  obtain ⟨a,b,ha,hb,hd⟩ := root_pair arch big st.1 closed pos
  rcases covering b.val.1 a.val.1 (first_nonzero hb.1 hb.2) (first_nonzero ha.1 ha.2) with h|h
  · exact contradict_hit arch st a b ha hb hd h
  · exact contradict_hit arch st b a hb ha ((inf_comm _ _).trans hd) h

/-- Negative answer to P. Conrad's question in the Kourovka Notebook, 16.47. -/
theorem kourovka_16_47 :
    ∃ (A : Type) (_ : AddCommGroup A), IsAddTorsionFree A ∧
      ¬ ∃ (_ : Lattice A), IsOrderedAddMonoid A ∧
        ∀ x y : A, (∀ n : ℕ, n • x ≤ y) → x ≤ 0 := by
  obtain ⟨I,T,big,hT,covering⟩ := selectors
  obtain ⟨G,st⟩ := markers T hT
  refine ⟨G, inferInstance, inferInstance, ?_⟩
  rintro ⟨lat,ord,arch⟩
  exact obstruction arch st big covering

end Conrad
