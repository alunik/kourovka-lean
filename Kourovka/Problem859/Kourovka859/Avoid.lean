import Kourovka859.Cosets
import Kourovka859.Escape

open Set Topology
open scoped Pointwise
namespace Protasov

variable {G : Type*} [Group G] [TopologicalSpace G]

def Away (m : ℕ) (B : Set G) (g : G) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ m → g ^ i ∉ B

/-- The previously imposed constraints survive an arbitrary prescribed
compact normal perturbation. The first m powers can in addition avoid
any finite union of cosets of proper open subgroups. -/
private def Robust (m : ℕ) (P : G → Prop) : Prop :=
  ∀ B : Set G, Thin B → ∀ L : Subgroup G, Good L →
    ∃ g : G, Away m B g ∧ ∀ l ∈ L, P (l * g)

omit [TopologicalSpace G] in
private theorem powers_diff (K : Subgroup G) [K.Normal] {k : G} (hk : k ∈ K)
    (g : G) (i : ℕ) : g^i * ((k*g)^i)⁻¹ ∈ K := by
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' K _ = 1
  have h : QuotientGroup.mk' K k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
  rw [map_mul, map_inv, map_pow, map_pow, map_mul, h, one_mul, mul_inv_cancel]

omit [TopologicalSpace G] in
private theorem adjust {L H : Subgroup G} [L.Normal] {a g : G} (m : ℕ)
    (hg : g ^ m * a⁻¹ ∉ L ⊔ H) (l : G) (hl : l ∈ L) :
    (l * g) ^ m * a⁻¹ ∉ H := by
  intro h
  apply hg
  exact Subgroup.mem_sup_of_normal_left.mpr
    ⟨_,powers_diff L hl g m,_,h,by group⟩

private theorem iso_zero (rd : Dense (Rad G)) (iso : Isolates G)
    [IsTopologicalGroup G] (H : Subgroup G) (ho : IsOpen (H : Set G)) (hp : H ≠ ⊤)
    (m : ℕ) : ∃ K : Subgroup G, Good K ∧ ∃ C : Set G, Thin C ∧
      ∀ g : G, Away m C g → ∃ k ∈ K, k ∉ H ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ m → g^i * k * (g^i)⁻¹ ∈ H := by
  cases m with
  | succ m => exact iso H ho hp _ (Nat.succ_pos m)
  | zero =>
    obtain ⟨a,ha⟩ := not_forall.mp (mt (H.eq_top_iff').mpr hp)
    obtain ⟨x,⟨K,hn,hc,hx⟩,hout⟩ := rd.exists_mem_open
      (H.isClosed_of_isOpen ho).isOpen_compl ⟨a,ha⟩
    exact ⟨K, ⟨hn,hc⟩, ∅, .empty, fun _ _ => ⟨x,hx,hout,fun _ i j => by omega⟩⟩

variable [IsTopologicalGroup G]

private theorem add_coset (nf : NoFinite G) (rd : Dense (Rad G)) (iso : Isolates G)
    (m : ℕ) (H : Subgroup G) (a : G) (ho : IsOpen (H : Set G)) (hp : H ≠ ⊤)
    (P : G → Prop) (hP : Robust m P) :
    Robust m (fun x => P x ∧ x ^ (m+1) * a⁻¹ ∉ H) := by
  intro B hb L hl
  let _ := hl.1
  let M := L ⊔ H
  obtain ⟨K,hk,C,hc,act⟩ := iso_zero rd iso M
    (Subgroup.isOpen_mono le_sup_right ho) (sup_ne nf hl ho hp) m
  let _ := hk.1
  obtain ⟨g,avoid,keep⟩ := hP _ (.union (thin_mul nf hk hb) hc) _ (hl.sup hk)
  have step (k : G) (h : k ∈ K) (hnew : (k*g) ^ (m+1) * a⁻¹ ∉ M) :
      Away m B (k*g) ∧ ∀ l ∈ L, P (l*(k*g)) ∧ (l*(k*g)) ^ (m+1) * a⁻¹ ∉ H := by
    constructor
    · intro i hi hi' he
      exact avoid i hi hi' (Or.inl (mem_mul.mpr
        ⟨_, powers_diff K h g i, _, he, inv_mul_cancel_right _ _⟩))
    · intro l hmem
      refine ⟨?_, adjust (L := L) (H := H) _ hnew l hmem⟩
      rw [← mul_assoc]
      exact keep _ (Subgroup.mem_sup_of_normal_right.mpr ⟨l,hmem,k,h,rfl⟩)
  by_cases hbad : g ^ (m+1) * a⁻¹ ∈ M
  · obtain ⟨k, h, hkout, htr⟩ := act g fun i hi hj he => avoid i hi hj (.inr he)
    refine ⟨k*g, step k h ?_⟩
    intro hin
    apply pow_escape M g k hkout m htr
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
      M.mul_mem hin (M.inv_mem hbad)
  · exact ⟨1*g, step 1 K.one_mem (by simpa using hbad)⟩

private theorem add_thin (nf : NoFinite G) (rd : Dense (Rad G)) (iso : Isolates G)
    (m : ℕ) {C : Set G} (hc : Thin C) (P : G → Prop) (hP : Robust m P) :
    Robust m (fun x => P x ∧ x ^ (m+1) ∉ C) := by
  induction hc generalizing P with
  | empty => simpa using hP
  | coset H a ho hp => exact add_coset nf rd iso m H a ho hp P hP
  | union _ _ h₁ h₂ =>
    simp only [Set.mem_union, not_or, ← and_assoc]
    exact h₂ _ (h₁ _ hP)

theorem avoid_powers (nf : NoFinite G) (rd : Dense (Rad G)) (iso : Isolates G)
    (m : ℕ) (B : Set G) (hb : Thin B) : ∃ g : G, Away m B g := by
  induction m generalizing B with
  | zero => exact ⟨1, fun _ i j => by omega⟩
  | succ m ih =>
    have start : Robust m (fun _ : G => True) := by
      intro C hc _ _
      obtain ⟨g,hg⟩ := ih C hc
      exact ⟨g,hg,fun _ _ => trivial⟩
    have zero : Good (⊥ : Subgroup G) :=
      ⟨inferInstance, by rw [Subgroup.coe_bot]; exact isCompact_singleton⟩
    obtain ⟨g,hg,hl⟩ := add_thin nf rd iso m hb _ start B hb ⊥ zero
    refine ⟨g,fun i hi hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · simpa using (hl 1 (Subgroup.one_mem _)).2
    · exact hg i hi (Nat.le_of_lt_succ hlt)

end Protasov
