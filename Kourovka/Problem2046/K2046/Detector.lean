import K2046.FiniteBalls
import K2046.Lamps

/-! The compact group detecting every element of the split lattice. -/
noncomputable section
namespace K2046

abbrev regular (n : ℕ) := MulAction.toPermHom (Q n) (Q n)
abbrev Block (n : ℕ) := Lamps (Q n) ⋊[lampAct (regular n)] Q n

instance (n : ℕ) : Finite (Block n) := by
  letI : Finite (Lamps (Q n)) :=
    Finite.of_injective (fun m : Lamps (Q n) => (m.toAdd : Q n → ZMod 2))
      (fun _ _ h => Multiplicative.toAdd.injective (Finsupp.ext (congrFun h)))
  exact Finite.of_injective (SemidirectProduct.equivProd (φ := lampAct (regular n)))
    SemidirectProduct.equivProd.injective

instance (n : ℕ) : TopologicalSpace (Block n) := ⊥
instance (n : ℕ) : DiscreteTopology (Block n) := ⟨rfl⟩

def projectLamp (n : ℕ) : A →* Block n where
  toFun a := ⟨push (readPath n) a.val.left, readPath n (a.val.right.1 root)⟩
  map_one' := SemidirectProduct.ext (map_one _) rfl
  map_mul' a b := by
    refine SemidirectProduct.ext ?_ (readPath_mul n ((mem_A _).mp a.2) _)
    change push (readPath n) (a.val.left * shift a.val.right b.val.left) = _
    rw [map_mul]
    exact congrArg (push (readPath n) a.val.left * ·)
      (push_equivariant (readPath n) AutT.subtype (regular n) a.val.right
        (readPath n (a.val.right.1 root)) (readPath_mul n ((mem_A _).mp a.2)) b.val.left)

abbrev H := ∀ n : ℕ, Block n
def detector : A →* H := MonoidHom.pi projectLamp

theorem detector_injective : Function.Injective detector := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  let f := a.val.left.toAdd
  let w := a.val.right
  let n := max (w.1 root).1.length (f.support.sup (fun x => x.1.length))
  have ea : projectLamp n a = 1 := congrFun ha n
  have ew : readPath n (w.1 root) = readPath n root :=
    congrArg SemidirectProduct.right ea
  have ef : f.mapDomain (readPath n) = 0 :=
    congrArg (fun b : Block n => b.left.toAdd) ea
  have hb : (f.support : Set V) ⊆ {x : V | x.1.length ≤ n} := by
    intro x hx
    exact le_trans (Finset.le_sup (f := fun x : V => x.1.length) hx) (le_max_right _ _)
  have hw : w.1 root ∈ {x : V | x.1.length ≤ n} := by
    change (w.1 root).1.length ≤ n
    exact le_max_left _ _
  have ho : root ∈ {x : V | x.1.length ≤ n} := Nat.zero_le n
  apply Subtype.ext
  refine SemidirectProduct.ext ?_ (W_ext ((mem_A _).mp a.2) W.one_mem
    (readPath_injOn n hw ho ew))
  apply Multiplicative.toAdd.injective
  apply Finsupp.ext
  intro v
  change f v = 0
  by_cases hv : v ∈ f.support
  · rw [← Finsupp.mapDomain_apply' _ f hb (readPath_injOn n) (hb hv), ef]
    rfl
  · exact Finsupp.notMem_support_iff.mp hv

/-- Each finite target supplies one regular orbit of the compact group. -/
abbrev Slot := Σ n : ℕ, Block n
instance : TopologicalSpace Slot := ⊥
instance : DiscreteTopology Slot := ⟨rfl⟩

instance : MulAction H Slot where
  smul h i := ⟨i.1,h i.1 * i.2⟩
  one_smul := by rintro ⟨n,b⟩; change Sigma.mk n (1 * b) = _; rw [one_mul]
  mul_smul := by
    rintro g h ⟨n,b⟩
    change Sigma.mk n (g n * h n * b) = Sigma.mk n (g n * (h n * b))
    rw [mul_assoc]

instance : ContinuousSMul H Slot where
  continuous_smul := by
    apply continuous_prod_of_discrete_right.mpr
    rintro ⟨n,b⟩
    exact (continuous_of_discreteTopology (f := fun a : Block n =>
      (⟨n,a*b⟩ : Slot))).comp (continuous_apply n)

lemma slots_faithful (h : H) (he : ∀ i : Slot, h • i = i) : h = 1 := by
  funext n
  have e : (⟨n,h n * 1⟩ : Slot) = ⟨n,1⟩ := he ⟨n,1⟩
  exact (mul_one _).symm.trans (sigma_mk_injective e)

end K2046
