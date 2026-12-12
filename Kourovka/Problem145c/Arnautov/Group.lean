import Arnautov.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable

/-! Finitary affine transformations and the subgroups acting on tails. -/
noncomputable section
namespace Arnautov

theorem Off.restrict {S T : Set ℕ} {g : E} (hg : Off S g) (h : T ⊆ S) : Off T g :=
  ⟨fun i hi => hg.1 i (h hi), fun i hi => hg.2 i (h hi)⟩

def block (S : Set ℕ) : Subgroup E where
  carrier := {g | Off S g}
  one_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    intro g h hg hh
    change Off S g at hg
    change Off S h at hh
    constructor
    · intro i hi x
      exact (hg.1 i hi (h x)).trans (hh.1 i hi x)
    · intro i hi
      exact (congrArg g.linear (hh.2 i hi)).trans (hg.2 i hi)
  inv_mem' := by
    intro g hg
    change Off S g at hg
    constructor
    · intro i hi x
      have hx := hg.1 i hi (g.symm x)
      rw [g.apply_symm_apply] at hx
      exact hx.symm
    · intro i hi
      exact g.linear.symm_apply_eq.mpr (hg.2 i hi).symm

def finitary : Subgroup E where
  carrier := {g | Bdd g}
  one_mem' := ⟨0, (block (Set.Ici 0)).one_mem⟩
  mul_mem' := by
    rintro g h ⟨m, hg⟩ ⟨n, hh⟩
    exact ⟨max m n, (block (Set.Ici (max m n))).mul_mem
      (hg.restrict (Set.Ici_subset_Ici.mpr (le_max_left m n)))
      (hh.restrict (Set.Ici_subset_Ici.mpr (le_max_right m n)))⟩
  inv_mem' := by
    rintro g ⟨m, hg⟩
    exact ⟨m, (block (Set.Ici m)).inv_mem hg⟩

abbrev G := ↥finitary

def A (n : ℕ) : Subgroup G := (block (Set.Iio n)).comap finitary.subtype

theorem antiA : Antitone A := by
  intro m n h g hg
  change Off (Set.Iio n) (g : E) at hg
  exact hg.restrict (Set.Iio_subset_Iio h)

theorem sepA (g : G) (hg : ∀ n, g ∈ A n) : g = 1 := by
  apply Subtype.ext
  apply AffineEquiv.ext
  intro x
  apply Finsupp.ext
  intro i
  have hi : Off (Set.Iio (i + 1)) (g : E) := hg (i + 1)
  exact hi.1 i (Nat.lt_succ_self i) x

/-- For a given input, only the directions in its support matter. -/
private theorem linear_on_support {g h : E} (x : V)
    (he : ∀ i ∈ x.support, g.linear (e i) = h.linear (e i)) :
    g.linear x = h.linear x := by
  have hs : ∑ i ∈ x.support, Finsupp.single i (x i) = x := Finsupp.sum_single x
  calc
    g.linear x = g.linear (∑ i ∈ x.support, Finsupp.single i (x i)) :=
      congrArg g.linear hs.symm
    _ = h.linear (∑ i ∈ x.support, Finsupp.single i (x i)) := by
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : Finsupp.single i (x i) = x i • e i := (Finsupp.smul_single_one i (x i)).symm
      rw [hi', map_smul, map_smul, he i hi]
    _ = h.linear x := congrArg h.linear hs

private theorem Off.on_displacement {S T : Set ℕ} {g h : E}
    (hg : Off S g) (hh : Off T h) (hst : ∀ i, i ∈ S ∨ i ∈ T) (x : V) :
    g (h x) = h x - x + g x := by
  have hfix : g.linear (h x - x) = h x - x := by
    apply linear_on_support (h := (1 : E))
    intro i hi
    apply hg.2
    exact (hst i).resolve_right fun ht =>
      (Finsupp.mem_support_iff.mp hi) (sub_eq_zero.mpr (hh.1 i ht x))
  calc
    g (h x) = g (h x - x + x) := by rw [sub_add_cancel]
    _ = g.linear (h x - x) + g x := g.map_vadd x (h x - x)
    _ = h x - x + g x := by rw [hfix]

theorem centralA : ∀ g : G, ∃ n, ∀ h ∈ A n, Commute g h := by
  intro g
  obtain ⟨m, hg⟩ := (show Bdd (g : E) from g.property)
  refine ⟨m, ?_⟩
  intro h hh
  change Off (Set.Iio m) (h : E) at hh
  apply Subtype.ext
  apply AffineEquiv.ext
  intro x
  change g.val (h.val x) = h.val (g.val x)
  rw [hg.on_displacement hh (fun i => (lt_or_ge i m).symm) x,
    hh.on_displacement hg (fun i => lt_or_ge i m) x,
    sub_add_eq_add_sub, sub_add_eq_add_sub, add_comm]

/-- Record the deviations of the linear part from the coordinate basis. -/
private def correction (g : G) : ℕ →₀ V :=
  Finsupp.ofSupportFinite (fun i => g.val.linear (e i) - e i) (by
    obtain ⟨m, hg⟩ := (show Bdd (g : E) from g.property)
    apply (Finset.range m).finite_toSet.subset
    intro i hi
    change g.val.linear (e i) - e i ≠ 0 at hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun hm => hi (sub_eq_zero.mpr (hg.2 i hm))))

instance : Countable G := by
  refine Function.Injective.countable (f := fun g : G => (g.val 0, correction g)) ?_
  intro g h heq
  have hz : g.val 0 = h.val 0 := congrArg Prod.fst heq
  have hc : correction g = correction h := congrArg Prod.snd heq
  have he : ∀ i, g.val.linear (e i) = h.val.linear (e i) := fun i =>
    sub_left_injective (b := e i) (congrArg (fun c : ℕ →₀ V => c i) hc)
  apply Subtype.ext
  apply AffineEquiv.ext
  intro x
  have hn (a : E) : a x = a.linear x + a 0 := by
    calc
      a x = a (x + 0) := by rw [add_zero]
      _ = a.linear x + a 0 := a.map_vadd 0 x
  rw [hn g.val, hn h.val, hz, linear_on_support (g := g.val) (h := h.val) x (fun i _ => he i)]

end Arnautov
