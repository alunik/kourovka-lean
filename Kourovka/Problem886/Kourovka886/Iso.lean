import Kourovka886.Common

open Set Topology
open scoped commutatorElement

namespace Charin

variable {G : Type*} [Group G]

/-- The lower central series of the derived subgroup of K, in the ambient group. -/
private def level (K : Subgroup G) : ℕ → Subgroup G
  | 0 => ⁅K, K⁆
  | n + 1 => ⁅level K n, ⁅K, K⁆⁆

private lemma level_mono {K L : Subgroup G} (h : K ≤ L) (n : ℕ) :
    level K n ≤ level L n := by
  induction n with
  | zero => exact Subgroup.commutator_mono h h
  | succ n ih => exact Subgroup.commutator_mono ih (Subgroup.commutator_mono h h)

section Density

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A subgroup containing the commutators of two dense sets is dense. -/
private theorem dense_of_comm (pf : Perf G) {A B : Set G}
    (da : Dense A) (db : Dense B) (H : Subgroup G)
    (h : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ H) : Dense (H : Set G) := by
  have hc : Continuous (fun z : G × G => ⁅z.1, z.2⁆) := by
    simp only [commutatorElement_def]
    fun_prop
  have hle : commutator G ≤ H.topologicalClosure := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    exact (da.prod db).induction (P := fun z => ⁅z.1, z.2⁆ ∈ H.topologicalClosure)
      (fun z hz => H.le_topologicalClosure (h _ hz.1 _ hz.2))
      (H.isClosed_topologicalClosure.preimage hc) (a, b)
  exact Dense.of_closure (Dense.mono (show (commutator G : Set G) ⊆ closure (H : Set G)
    from hle) pf)

/-- The union is a subgroup since the compact normal subgroups are directed. -/
private def levels (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : Subgroup G where
  carrier := {x | ∃ K : Subgroup G, Good K ∧ x ∈ level K n}
  one_mem' := by
    refine ⟨⊥, ⟨inferInstance, ?_⟩, (level ⊥ n).one_mem⟩
    simpa only [Subgroup.coe_bot] using (isCompact_singleton (x := (1 : G)))
  inv_mem' := by
    rintro _ ⟨K, hK, hx⟩
    exact ⟨K, hK, (level K n).inv_mem hx⟩
  mul_mem' := by
    rintro _ _ ⟨K, hK, hx⟩ ⟨L, hL, hy⟩
    exact ⟨K ⊔ L, hK.sup hL, (level (K ⊔ L) n).mul_mem
      (level_mono le_sup_left n hx) (level_mono le_sup_right n hy)⟩

theorem dense_derived (pf : Perf G) (rd : Dense (Rad G)) :
    Dense {x : G | ∃ K : Subgroup G, Good K ∧ x ∈ ⁅K,K⁆} := by
  apply dense_of_comm pf rd rd (levels G 0)
  rintro x ⟨K, hk, ck, hx⟩ y ⟨L, hl, cl, hy⟩
  have hKL : Good (K ⊔ L) := Good.sup ⟨hk, ck⟩ ⟨hl, cl⟩
  exact ⟨K ⊔ L, hKL, Subgroup.commutator_mem_commutator
    (show x ∈ K ⊔ L from (le_sup_left : K ≤ K ⊔ L) hx)
    (show y ∈ K ⊔ L from (le_sup_right : L ≤ K ⊔ L) hy)⟩

private theorem dense_levels (pf : Perf G) (rd : Dense (Rad G)) (n : ℕ) :
    Dense (levels G n : Set G) := by
  induction n with
  | zero => exact dense_derived pf rd
  | succ n ih =>
    apply dense_of_comm pf ih (dense_derived pf rd)
    rintro x ⟨K, hK, hx⟩ y ⟨L, hL, hy⟩
    have ha : x ∈ level (K ⊔ L) n := level_mono le_sup_left n hx
    have hb : y ∈ ⁅K ⊔ L, K ⊔ L⁆ := Subgroup.commutator_mono le_sup_right le_sup_right hy
    exact ⟨K ⊔ L, hK.sup hL, Subgroup.commutator_mem_commutator ha hb⟩

end Density

section Conjugates

variable {K U : Subgroup G} {a b x y : G}

private lemma congr_mul (ha : a ∈ K) (hx : a * x⁻¹ ∈ shield K U)
    (hy : b * y⁻¹ ∈ shield K U) : (a * b) * (x * y)⁻¹ ∈ shield K U := by
  rw [show (a * b) * (x * y)⁻¹ = a * (b * y⁻¹) * a⁻¹ * (a * x⁻¹) by group]
  exact (shield K U).mul_mem (shield_conj ha hy) hx

private lemma congr_inv (ha : a ∈ K) (hx : a * x⁻¹ ∈ shield K U) :
    a⁻¹ * (x⁻¹)⁻¹ ∈ shield K U := by
  rw [show a⁻¹ * (x⁻¹)⁻¹ = a⁻¹ * (a * x⁻¹)⁻¹ * (a⁻¹)⁻¹ by group]
  exact shield_conj (K.inv_mem ha) ((shield K U).inv_mem hx)

private lemma congr_comm (ha : a ∈ K) (hb : b ∈ K)
    (hx : a * x⁻¹ ∈ shield K U) (hy : b * y⁻¹ ∈ shield K U) :
    ⁅a, b⁆ * ⁅x, y⁆⁻¹ ∈ shield K U := by
  rw [commutatorElement_def, commutatorElement_def]
  exact congr_mul (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha))
    (congr_mul (K.mul_mem ha hb) (congr_mul ha hx hy) (congr_inv ha hx)) (congr_inv hb hy)

private lemma comm_mem_left (ha : a ∈ shield K U) (hb : b ∈ K) :
    ⁅a, b⁆ ∈ shield K U := by
  simpa only [commutatorElement_def, mul_assoc] using
    (shield K U).mul_mem ha (shield_conj hb ((shield K U).inv_mem ha))

private lemma comm_mem_right (ha : a ∈ K) (hb : b ∈ shield K U) :
    ⁅a, b⁆ ∈ shield K U := by
  simpa only [commutatorElement_inv] using (shield K U).inv_mem (comm_mem_left hb ha)

/-- A representative of x modulo the K-core of U whose first s translates
are all in that core. Conjugation by g need not preserve the core. -/
private def Liftable (K U : Subgroup G) (g : G) (s : ℕ) (x : G) : Prop :=
  ∃ z ∈ K, z * x⁻¹ ∈ shield K U ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ s → g^i * z * (g^i)⁻¹ ∈ shield K U

private lemma liftable_comm {s : ℕ} {g : G} (hn : K.Normal)
    (hx : Liftable K U g s x) (hb : b ∈ K) (hy : b * y⁻¹ ∈ shield K U)
    (hpos : g^(s+1) * b * (g^(s+1))⁻¹ ∈ shield K U) :
    Liftable K U g (s+1) ⁅x, y⁆ := by
  obtain ⟨a, ha, hac, hat⟩ := hx
  refine ⟨⁅a, b⁆, Subgroup.commutator_le_self K (Subgroup.commutator_mem_commutator ha hb),
    congr_comm ha hb hac hy, ?_⟩
  intro i hi hi'
  rw [conjugate_commutatorElement]
  rcases Nat.lt_or_eq_of_le hi' with h | rfl
  · exact comm_mem_left (hat i hi (Nat.le_of_lt_succ h)) (hn.conj_mem _ hb _)
  · exact comm_mem_right (hn.conj_mem _ ha _) hpos

/-- Each commutator cancels its earlier translates using the left argument
and cancels the last translate using the right argument. The property then
extends to the entire subgroup generated by these commutators. -/
private lemma lift_level {g : G} (hn : K.Normal) (n : ℕ)
    (hsep : ∀ i : ℕ, 1 ≤ i → i ≤ n+1 → ∀ y ∈ ⁅K, K⁆,
      ∃ b ∈ K, b * y⁻¹ ∈ shield K U ∧ g^i * b * (g^i)⁻¹ ∈ shield K U)
    (x : G) (hx : x ∈ level K n) : Liftable K U g (n+1) x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨b, hb, hc, ht⟩ := hsep 1 le_rfl le_rfl x hx
    refine ⟨b, hb, hc, ?_⟩
    intro i hi hi'
    have he : i = 1 := le_antisymm hi' hi
    subst i
    exact ht
  | succ n ih =>
    rw [level, Subgroup.commutator_def] at hx
    induction hx using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hz
      have hleft := ih (fun i hi hi' => hsep i hi (Nat.le_succ_of_le hi')) p hp
      obtain ⟨b, hb, hc, ht⟩ := hsep (n+2) (Nat.succ_le_succ (Nat.zero_le _)) le_rfl q hq
      exact liftable_comm hn hleft hb hc ht
    | one =>
      exact ⟨1, K.one_mem, by simp, fun _ _ _ => by simp⟩
    | mul p q _ _ hp hq =>
      obtain ⟨a, ha, hc, ht⟩ := hp
      obtain ⟨b, hb, hd, hu⟩ := hq
      refine ⟨a * b, K.mul_mem ha hb, congr_mul ha hc hd, ?_⟩
      intro i hi hi'
      rw [← conj_mul]
      exact (shield K U).mul_mem (ht i hi hi') (hu i hi hi')
    | inv p _ hp =>
      obtain ⟨a, ha, hc, ht⟩ := hp
      refine ⟨a⁻¹, K.inv_mem ha, congr_inv ha hc, ?_⟩
      intro i hi hi'
      rw [← conj_inv]
      exact (shield K U).inv_mem (ht i hi hi')

end Conjugates

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem isolates (pf : Perf G) (rd : Dense (Rad G)) (sep : Separates G) : Isolates G := by
  intro U hu cu s hs
  by_cases hall : ∀ x : G, x ∈ U
  · have htop : U = ⊤ := top_unique (fun x _ => hall x)
    subst U
    exact ⟨⊤, ⟨inferInstance, cu⟩, _, cu,
      fun g hg => (hg 1 le_rfl hs (hall _)).elim⟩
  obtain ⟨t, ht⟩ := not_forall.mp hall
  cases s with
  | zero => exact (Nat.lt_irrefl _ hs).elim
  | succ n =>
    obtain ⟨x, hx, hout⟩ := (dense_levels pf rd n).exists_mem_open
      cu.isClosed.isOpen_compl ⟨t, ht⟩
    obtain ⟨K, hK, hxK⟩ := hx
    obtain ⟨C, hC, act⟩ := sep K (shield K U) hK (shield_open hK.2 hu)
    refine ⟨K, hK, C, hC, ?_⟩
    intro g hg
    have hsep : ∀ i : ℕ, 1 ≤ i → i ≤ n+1 → ∀ y ∈ ⁅K, K⁆,
        ∃ b ∈ K, b * y⁻¹ ∈ shield K U ∧ g^i * b * (g^i)⁻¹ ∈ shield K U := by
      intro i hi hi' y hy
      obtain ⟨b, hb, ht, hc⟩ := act (g^i) (hg i hi hi') y hy
      exact ⟨b, hb, shield_le K _ (mem_shield.mpr hc), ht⟩
    obtain ⟨k, hk, hc, ht⟩ := lift_level hK.1 n hsep x hxK
    refine ⟨k, hk, ?_, fun i hi hi' => shield_le K U (ht i hi hi')⟩
    intro hku
    apply hout
    change x ∈ U
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using
      U.mul_mem (U.inv_mem (shield_le K U hc)) hku

end Charin
