import K62.Defs

/-! The abelian feasibility test in §1. We present the universal group additively
and use its multiplicative copy when applying `K62.Fits`. -/

set_option autoImplicit false
namespace K62
universe u
variable {Q : Type u} [Group Q]

namespace Universal

/-- One generator for each ordered pair of elements of Q. -/
def symbol (x y : Q) : FreeAbelianGroup (Q × Q) := FreeAbelianGroup.of (x, y)

/-- Normalization, the cocycle identity, and symmetry on nonedges. -/
inductive Relation (N : Q → Set Q) : FreeAbelianGroup (Q × Q) → Prop
  | left (x : Q) : Relation N (symbol 1 x)
  | right (x : Q) : Relation N (symbol x 1)
  | cocycle (x y z : Q) : Relation N
      ((symbol x y + symbol (x * y) z) - (symbol y z + symbol x (y * z)))
  | nonedge (x y : Q) (h : y ∉ N x) : Relation N (symbol x y - symbol y x)

def relations (N : Q → Set Q) : AddSubgroup (FreeAbelianGroup (Q × Q)) :=
  AddSubgroup.closure {r | Relation N r}

abbrev Coeff (N : Q → Set Q) := FreeAbelianGroup (Q × Q) ⧸ relations N

/-- The universal table takes each pair to the class of its generator. -/
def entry (N : Q → Set Q) (x y : Q) : Coeff N :=
  QuotientAddGroup.mk' (relations N) (symbol x y)

private theorem vanishes {N : Q → Set Q} {r : FreeAbelianGroup (Q × Q)}
    (h : Relation N r) : QuotientAddGroup.mk' (relations N) r = 0 := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure h

theorem table (N : Q → Set Q) :
    Table (fun x y => Multiplicative.ofAdd (entry N x y)) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x y z => ?_⟩
  · exact congrArg Multiplicative.ofAdd (vanishes (Relation.left (N := N) x))
  · exact congrArg Multiplicative.ofAdd (vanishes (Relation.right (N := N) x))
  · have h := vanishes (Relation.cocycle (N := N) x y z)
    rw [map_sub, map_add, map_add, sub_eq_zero] at h
    exact congrArg Multiplicative.ofAdd h

theorem nonedge {N : Q → Set Q} {x y : Q} (h : y ∉ N x) :
    entry N x y = entry N y x := by
  have hz := vanishes (Relation.nonedge x y h)
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- Every table satisfying the homogeneous equations factors uniquely through
the universal group, even if some prescribed differences vanish. -/
theorem factor {A : Type u} [CommGroup A] {N : Q → Set Q} {f : Q → Q → A}
    (ht : Table f) (hs : ∀ x y, y ∉ N x → f x y = f y x) :
    ∃! φ : Coeff N →+ Additive A, ∀ x y, φ (entry N x y) = Additive.ofMul (f x y) := by
  let e : FreeAbelianGroup (Q × Q) →+ Additive A :=
    FreeAbelianGroup.lift (fun p : Q × Q => Additive.ofMul (f p.1 p.2))
  have he (x y : Q) : e (symbol x y) = Additive.ofMul (f x y) :=
    FreeAbelianGroup.lift_apply_of _ (x, y)
  have hk : relations N ≤ e.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro r hr
    apply AddMonoidHom.mem_ker.mpr
    change Relation N r at hr
    cases hr with
    | left x => rw [he, ht.1 x, ofMul_one]
    | right x => rw [he, ht.2.1 x, ofMul_one]
    | cocycle x y z =>
      rw [map_sub, map_add, map_add, sub_eq_zero, he, he, he, he]
      exact congrArg Additive.ofMul (ht.2.2 x y z)
    | nonedge x y h => rw [map_sub, sub_eq_zero, he, he, hs x y h]
  let φ := QuotientAddGroup.lift (relations N) e hk
  have hφ (x y : Q) : φ (entry N x y) = Additive.ofMul (f x y) := by
    unfold φ entry
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk, he]
  refine ⟨φ, hφ, ?_⟩
  intro ψ hψ
  apply QuotientAddGroup.addMonoidHom_ext (relations N)
  apply FreeAbelianGroup.lift_ext
  rintro ⟨x, y⟩
  exact (hψ x y).trans (hφ x y).symm

end Universal

/-- With the isolated vertex and compulsory edges fixed, a single coefficient
group realizes all required inequalities exactly when each prescribed difference
is nonzero in the universal quotient. -/
theorem universal_iff (N : Q → Set Q) (hiso : ∀ x, N x = ∅ ↔ x = 1)
    (hedge : ∀ x y, x * y ≠ y * x → y ∈ N x) :
    (∃ (A : Type u) (_ : CommGroup A) (f : Q → Q → A), Fits N f) ↔
      ∀ x y, y ∈ N x → x * y = y * x →
        Universal.entry N x y - Universal.entry N y x ≠ 0 := by
  constructor
  · rintro ⟨A, inst, f, hf⟩
    have hs (x y : Q) (hn : y ∉ N x) : f x y = f y x := by
      by_contra hne
      exact hn ((hf.2.2 x y).mpr fun h => hne h.2)
    obtain ⟨φ, hφ, _⟩ := Universal.factor hf.1 hs
    intro x y hy hc hz
    apply (hf.2.2 x y).mp hy
    refine ⟨hc, Additive.ofMul.injective ?_⟩
    rw [← hφ, ← hφ, sub_eq_zero.mp hz]
  · intro survives
    refine ⟨Multiplicative (Universal.Coeff N), inferInstance,
      (fun x y => Multiplicative.ofAdd (Universal.entry N x y)), Universal.table N, hiso, ?_⟩
    intro x y
    constructor
    · rintro hy ⟨hc, he⟩
      exact survives x y hy hc (sub_eq_zero.mpr (Multiplicative.ofAdd.injective he))
    · intro h
      by_contra hn
      have hc : x * y = y * x := by
        by_contra hne
        exact hn (hedge x y hne)
      exact h ⟨hc, congrArg Multiplicative.ofAdd (Universal.nonedge hn)⟩

end K62
