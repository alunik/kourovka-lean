import K1845.Filter
import K1845.Base
import K1845.Calc

/-! Numerical depth of a derived term. -/
noncomputable section
namespace K1845
open Subgroup
open scoped commutatorElement

def family (G : Type*) [Group G] : Set (Subgroup G) :=
  Set.range fun k : ℕ => ⁅L G (k+2), L G (k+2)⁆

variable {G : Type*} [Group G] [Finite G] {p n : ℕ} [hp : Fact p.Prime]

instance finiteFamily : Finite (family G) :=
  Finite.of_injective (fun U : family G => (U.val : Set G))
    (fun _ _ e => Subtype.ext (SetLike.coe_injective e))

theorem family_pos : 1 ≤ Nat.card (family G) := by
  have : Nonempty (family G) := ⟨⟨_,0,rfl⟩⟩
  exact Nat.card_pos

namespace MaxClass
omit [Finite G] hp in
theorem orderTest (h : MaxClass G p n) {i j : ℕ} (hi : 1 ≤ i)
    (hin : i < n) (hle : L G i ≤ L G j) : j ≤ i := by
  by_contra! hn
  exact (h.strictStep hi hin).not_ge (hle.trans (antiL hn))

omit [Finite G] hp in
theorem termIndex (h : MaxClass G p n) {i j : ℕ} (hi : 2 ≤ i) (hj : j ≤ n)
    (hle : L G i ≤ L G j) : j ≤ i := by
  by_cases hin : i < n
  · exact h.orderTest (by omega) hin hle
  omega

theorem depths (h : MaxClass G p n) :
    ∃ f : ℕ → ℕ, (∀ i, 2 ≤ f i) ∧ (∀ i, f i ≤ n) ∧
      (∀ i, ⁅L G i,L G i⁆ = L G (f i)) := by
  have aux (i : ℕ) : ∃ j, 2 ≤ j ∧ j ≤ n ∧ ⁅L G i,L G i⁆ = L G j :=
    h.term _ (commutator_mono le_top le_top)
  exact ⟨fun i => (aux i).choose, fun i => (aux i).choose_spec.1,
    fun i => (aux i).choose_spec.2.1, fun i => (aux i).choose_spec.2.2⟩

theorem no_skips (h : MaxClass G p n) {i m : ℕ} (hi : 2 ≤ i)
    (hm : 2 ≤ m) (hml : m < n) (hd : ⁅L G i,L G i⁆ = L G m) :
    ⁅L G i,L G (i+1)⁆ = L G m := by
  have hle : ⁅L G i,L G (i+1)⁆ ≤ L G m :=
    (commutator_mono_right (antiL (Nat.le_succ i))).trans hd.le
  obtain ⟨j,_,hj,eq⟩ := h.term _ (hle.trans (antiL hm))
  by_cases hjm : j ≤ m
  · exact le_antisymm hle ((antiL hjm).trans eq.ge)
  have small : ⁅L G i,L G (i+1)⁆ ≤ L G (m+1) := eq.le.trans (antiL (by omega))
  have small' : ⁅L G (i+1),L G i⁆ ≤ L G (m+1) := by rwa [commutator_comm]
  have him := h.orderTest (by omega : 1 ≤ m) hml (hd.ge.trans (commutator_le_left _ _))
  obtain ⟨u⟩ := h.coord hi (by omega)
  obtain ⟨d⟩ := h.coord hm hml
  obtain ⟨z,hz,ez⟩ := u.surj 1
  apply False.elim
  apply (h.strictStep (by omega) hml).not_ge
  rw [← hd, commutator_le]
  intro x hx y hy
  apply (d.ker (hd.le (commutator_mem_commutator hx hy))).mp
  rw [d.comm_formula u u (by omega) hd.le small' small hx hy hz hz ez ez]
  simp

end MaxClass

structure Values (G : Type*) [Group G] (n : ℕ) (f : ℕ → ℕ) : Prop where
  low : ∀ i, 2 ≤ f i
  cap : ∀ i, f i ≤ n
  eq : ∀ i, ⁅L G i,L G i⁆ = L G (f i)

namespace MaxClass
variable {f : ℕ → ℕ}

omit [Finite G] hp in
theorem increasing (h : MaxClass G p n) (v : Values G n f) : Monotone f := by
  intro i j hij
  apply h.termIndex (v.low j) (v.cap i)
  rw [← v.eq, ← v.eq]
  exact commutator_mono (antiL hij) (antiL hij)

theorem slope (h : MaxClass G p n) (v : Values G n f)
    (i : ℕ) (hi : 2 ≤ i) (hn : f i < n) : 2*i+1 ≤ f i := by
  have e := h.no_skips hi (v.low i) hn (v.eq i)
  have := h.orderTest (by have := v.low i; omega : 1 ≤ f i) hn
    (e.ge.trans (commL (by omega) (by omega)))
  omega

omit hp in
theorem count_bound (h : MaxClass G p n) (v : Values G n f)
    (I : Finset ℕ) (hi : ∀ i ∈ I, 2 ≤ i) : (I.image f).card ≤ Nat.card (family G) := by
  have mem (k : ↥(I.image f)) : L G k.val ∈ family G := by
    obtain ⟨i, hi', e⟩ := Finset.mem_image.mp k.property
    refine ⟨i-2, ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel (hi i hi'), v.eq, e]
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_le_card_of_injective (fun k => (⟨L G k.val, mem k⟩ : family G))
  have bound (k : ↥(I.image f)) : 2 ≤ k.val ∧ k.val ≤ n := by
    obtain ⟨i, _, e⟩ := Finset.mem_image.mp k.property
    rw [← e]
    exact ⟨v.low i,v.cap i⟩
  intro x y he
  have eq : L G x.val = L G y.val := congrArg Subtype.val he
  exact Subtype.ext (le_antisymm (h.termIndex (bound y).1 (bound x).2 eq.ge)
    (h.termIndex (bound x).1 (bound y).2 eq.le))

end MaxClass
end K1845
