import Kourovka1751.Theorem

set_option autoImplicit false

open Set Filter Topology

namespace Kourovka1349

universe u

/-- In a Boolean group, adjoining one generator to a finite subgroup
gives a subgroup contained in the union of two translates. -/
private theorem finite_adjoin {X : Type u} [Group X] (hs : ∀ x : X, x * x = 1)
    (K : Subgroup X) (hk : (K : Set X).Finite) (a : X) :
    (Subgroup.closure (insert a (K : Set X)) : Set X).Finite := by
  let : CommGroup X := { ‹Group X› with
    mul_comm := fun x y => by
      have h := inv_eq_of_mul_eq_one_right (hs (x*y))
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (hs x),
        inv_eq_of_mul_eq_one_right (hs y)] at h
      exact h.symm }
  apply (hk.union (hk.image (fun x => a * x))).subset
  intro z hz
  change z ∈ Subgroup.closure (insert a (K : Set X)) at hz
  change z ∈ K ∨ ∃ w ∈ K, a * w = z
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact Or.inr ⟨1, K.one_mem, mul_one _⟩
    · exact Or.inl hx
  | one => exact Or.inl K.one_mem
  | mul x y _ _ ihx ihy =>
    rcases ihx with hx | ⟨u, hu, rfl⟩ <;> rcases ihy with hy | ⟨v, hv, rfl⟩
    · exact Or.inl (K.mul_mem hx hy)
    · exact Or.inr ⟨x * v, K.mul_mem hx hv, mul_left_comm _ _ _⟩
    · exact Or.inr ⟨u * y, K.mul_mem hu hy, (mul_assoc _ _ _).symm⟩
    · left
      rw [mul_mul_mul_comm, hs, one_mul]
      exact K.mul_mem hu hv
  | inv x _ ih =>
    rw [inv_eq_of_mul_eq_one_right (hs x)]
    exact ih

private theorem exists_chain {α : Type u} (b : α) (step : ℕ → α → α) :
    ∃ H : ℕ → α, H 0 = b ∧ ∀ n, H (n+1) = step n (H n) :=
  ⟨Nat.rec (motive := fun _ => α) b step, rfl, fun _ => rfl⟩

set_option maxHeartbeats 1200000 in
private theorem boolean_chain {X : Type u} [Group X] [Countable X]
    (hs : ∀ x : X, x * x = 1) :
    ∃ H : ℕ → Subgroup X, Monotone H ∧ (∀ n, (H n : Set X).Finite) ∧
      ∀ x : X, ∃ n, x ∈ H n := by
  obtain ⟨a, ha⟩ := exists_surjective_nat X
  obtain ⟨H, hzero, hstep⟩ := exists_chain (⊥ : Subgroup X)
    (fun n K => Subgroup.closure (insert (a n) (K : Set X)))
  refine ⟨H, monotone_nat_of_le_succ ?_, ?_, ?_⟩
  · intro n
    rw [hstep]
    intro x hx
    exact Subgroup.subset_closure (Set.mem_insert_of_mem (a n) (show x ∈ (H n : Set X) from hx))
  · intro n
    induction n with
    | zero =>
      rw [hzero, Subgroup.coe_bot]
      exact Set.finite_singleton (1 : X)
    | succ n ih =>
      rw [hstep]
      exact finite_adjoin hs (H n) ih (a n)
  · intro x
    obtain ⟨n, rfl⟩ := ha x
    refine ⟨n+1, ?_⟩
    rw [hstep]
    exact Subgroup.subset_closure (Set.mem_insert (a n) (H n : Set X))

section

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The original ultrafilter is recovered by mapping the restriction
back into G, since the subgroup is an identity neighborhood. -/
private theorem restrict_to_open (H : Subgroup G) (ho : IsOpen (H : Set G))
    (h : {p : Ultrafilter G | (p : Filter G) ≤ Filter.cofinite ∧
      (p : Filter G) ≤ 𝓝 (1 : G)}.Infinite) :
    {p : Ultrafilter H | (p : Filter H) ≤ Filter.cofinite ∧
      (p : Filter H) ≤ 𝓝 (1 : H)}.Infinite := by
  classical
  let r : G → H := fun x => if hx : x ∈ H then ⟨x,hx⟩ else 1
  let R (p : Ultrafilter G) : Ultrafilter H := p.map r
  have hrec (p : Ultrafilter G) (hp : (p : Filter G) ≤ 𝓝 (1 : G)) :
      Filter.map (Subtype.val : H → G) (R p : Filter H) = (p : Filter G) := by
    change Filter.map (Subtype.val : H → G) (Filter.map r (p : Filter G)) = _
    rw [Filter.map_map]
    have he : (Subtype.val : H → G) ∘ r =ᶠ[(p : Filter G)] id := by
      filter_upwards [hp (ho.mem_nhds H.one_mem)] with x hx
      simp [r, show x ∈ H from hx]
    exact (Filter.map_congr he).trans Filter.map_id
  intro hf
  apply h
  refine Set.Finite.of_injOn (f := R) ?_ ?_ hf
  · intro p hp
    have he := hrec p hp.2
    constructor
    · refine le_trans ?_ (Filter.comap_cofinite_le (Subtype.val : H → G))
      rw [← Filter.map_le_iff_le_comap, he]
      exact hp.1
    · have hn : 𝓝 (1 : H) = Filter.comap (Subtype.val : H → G) (𝓝 (1 : G)) :=
        nhds_subtype (H : Set G) (1 : H)
      rw [hn, ← Filter.map_le_iff_le_comap, he]
      exact hp.2
  · intro p hp q hq he
    apply Ultrafilter.coe_injective
    rw [← hrec p hp.2, ← hrec q hq.2, he]

/-- Copy a dense partition onto each left coset. -/
private theorem transfer [IsTopologicalGroup G] (H : Subgroup G) (S : Set H)
    (hs : Dense S) (ht : Dense Sᶜ) :
    ∃ T : Set G, Dense T ∧ Dense Tᶜ := by
  classical
  let proj (g : G) : H :=
    ⟨(QuotientGroup.mk g : G ⧸ H).out⁻¹ * g,
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk g : G ⧸ H))⟩
  have lift (A : Set H) (hA : Dense A) : Dense (proj ⁻¹' A) := by
    apply dense_iff_inter_open.mpr
    rintro U ho ⟨x, hx⟩
    let r : G := (QuotientGroup.mk x : G ⧸ H).out
    let t : H → G := fun y => r * y.val
    have hc : Continuous t := continuous_const.mul continuous_subtype_val
    have he : t (proj x) = x := mul_inv_cancel_left r x
    have hn : (t ⁻¹' U).Nonempty := ⟨proj x, show t (proj x) ∈ U from he.symm ▸ hx⟩
    obtain ⟨y, hy, ha⟩ := dense_iff_inter_open.mp hA _ (ho.preimage hc) hn
    have key : proj (t y) = y := by
      apply Subtype.ext
      change (QuotientGroup.mk (r * y.val) : G ⧸ H).out⁻¹ * (r * y.val) = y.val
      have hr : (QuotientGroup.mk r : G ⧸ H) = QuotientGroup.mk x :=
        QuotientGroup.out_eq' (QuotientGroup.mk x : G ⧸ H)
      rw [QuotientGroup.mk_mul_of_mem r y.property, hr]
      exact inv_mul_cancel_left r y.val
    exact ⟨t y, hy, show proj (t y) ∈ A from key.symm ▸ ha⟩
  exact ⟨proj ⁻¹' S, lift S hs, lift Sᶜ ht⟩

end

/-- Reduce the general result to groups exhausted by a sequence of finite subgroups. -/
theorem reduce_to_chain
    (aux : ∀ {X : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X],
      {p : Ultrafilter X | (p : Filter X) ≤ Filter.cofinite ∧ (p : Filter X) ≤ 𝓝 (1 : X)}.Infinite →
      ∀ H : ℕ → Subgroup X, Monotone H → (∀ n, (H n : Set X).Finite) →
        (∀ x : X, ∃ n, x ∈ H n) → ∃ S : Set X, Dense S ∧ Dense Sᶜ)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (h : {p : Ultrafilter G | (p : Filter G) ≤ Filter.cofinite ∧
      (p : Filter G) ≤ 𝓝 (1 : G)}.Infinite) :
    ∃ S : Set G, Dense S ∧ Dense Sᶜ := by
  classical
  have hnd : ¬ DiscreteTopology G := by
    intro hd
    obtain ⟨p, hp, ht⟩ := h.nonempty
    have h1 : {(1 : G)} ∈ (p : Filter G) := ht ((isOpen_discrete _).mem_nhds rfl)
    have h2 : {(1 : G)}ᶜ ∈ (p : Filter G) :=
      hp (Set.finite_singleton (1 : G)).compl_mem_cofinite
    obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (Filter.inter_mem h1 h2)
    exact hx' hx
  by_cases hb : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G).Countable ∧
      ∀ x ∈ H, x * x = 1
  · obtain ⟨H, ho, hc, hs⟩ := hb
    let : Countable H := hc.to_subtype
    have hs' (x : H) : x * x = 1 := Subtype.ext (hs x x.property)
    obtain ⟨K, hm, hf, hall⟩ := boolean_chain hs'
    obtain ⟨S, hS, hSc⟩ := aux (restrict_to_open H ho h) K hm hf hall
    exact transfer H S hS hSc
  · exact K1751.two_dense_pieces hnd hb

end Kourovka1349
