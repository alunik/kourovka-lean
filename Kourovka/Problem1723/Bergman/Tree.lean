import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! A binary tree on any countably infinite set, and the orbit of a
free ultrafilter concentrated on the zero path. Each bit is a proposition. -/

noncomputable section
namespace Bergman

open Set Equiv Function Filter

abbrev Tree := Σ n : ℕ, Fin n → Prop
abbrev Label := ℕ → Prop

def treePrefix (r : Label) (n : ℕ) : Tree := ⟨n, fun i => r i.val⟩

def zeroLabel : Label := fun _ => False

theorem tree_equiv (X : Type) [Countable X] [Infinite X] : Nonempty (Tree ≃ X) := by
  have : Infinite Tree :=
    Infinite.of_injective (treePrefix zeroLabel) (fun _ _ h => congrArg Sigma.fst h)
  exact inferInstance

variable {X : Type} (e : Tree ≃ X)

def point (r : Label) (n : ℕ) : X := e (treePrefix r n)

def branch (r : Label) : Set X := range (point e r)

theorem point_inj (r : Label) : Injective (point e r) :=
  fun _ _ h => congrArg Sigma.fst (e.injective h)

theorem branch_infinite (r : Label) : (branch e r).Infinite :=
  infinite_range_of_injective (point_inj e r)

theorem branch_inter (r s : Label) (hrs : r ≠ s) :
    (branch e r ∩ branch e s).Finite := by
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ s i :=
    Classical.byContradiction fun h => hrs (funext fun i => by_contradiction fun hn => h ⟨i, hn⟩)
  refine (Set.finite_range fun n : Fin (i+1) => point e r n).subset ?_
  rintro _ ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  have hmn : m = n := congrArg Sigma.fst (e.injective hm)
  subst m
  have hn : n ≤ i := by
    by_contra! hin
    have hh : (fun j : Fin n => s j.val) = (fun j : Fin n => r j.val) :=
      eq_of_heq (Sigma.mk.inj (e.injective hm)).2
    exact hi (congrFun hh ⟨i, hin⟩).symm
  exact ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩

theorem complement_infinite : (branch e zeroLabel)ᶜ.Infinite := by
  let r : Label := fun _ => True
  have hn : r ≠ zeroLabel := fun h => (congrFun h 0).mp trivial
  intro hf
  apply branch_infinite e r
  refine ((branch_inter e r zeroLabel hn).union hf).subset ?_
  intro x hx
  by_cases h : x ∈ branch e zeroLabel
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr h

def levels : Subgroup (Perm X) where
  carrier := {w | ∀ x, (e.symm (w x)).1 = (e.symm x).1}
  one_mem' _ := rfl
  mul_mem' {p q} hp hq x := (hp (q x)).trans (hq x)
  inv_mem' {p} hp x := by
    have h := hp (p.symm x)
    rw [p.apply_symm_apply] at h
    exact h.symm

theorem levels_finite (x : X) : {y | ∃ k ∈ levels e, k x = y}.Finite := by
  let n := (e.symm x).1
  refine (Set.finite_range fun b : Fin n → Prop => e ⟨n,b⟩).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  have h : (e.symm (k x)).1 = n := hk x
  have aux (t : Tree) (ht : t.1 = n) : ∃ b : Fin n → Prop, (⟨n, b⟩ : Tree) = t := by
    rcases t with ⟨m,b⟩
    change m = n at ht
    subst m
    exact ⟨b,rfl⟩
  obtain ⟨b,hb⟩ := aux _ h
  exact ⟨b, (congrArg e hb).trans (e.apply_symm_apply _)⟩

def relabel (r : Label) : Perm X := by
  classical
  exact e.permCongr (Equiv.sigmaCongrRight
    (fun n : ℕ => Equiv.swap (treePrefix zeroLabel n).2 (treePrefix r n).2))

theorem relabel_mem (r : Label) : relabel e r ∈ levels e := by
  intro x
  unfold relabel
  rw [Equiv.permCongr_apply, e.symm_apply_apply]
  rfl

theorem relabel_point (r : Label) (n : ℕ) :
    relabel e r (point e zeroLabel n) = point e r n := by
  classical
  simp [relabel, point, treePrefix, Equiv.sigmaCongrRight]

def baseFilter : Ultrafilter X := (hyperfilter ℕ).map (point e zeroLabel)

theorem base_free : ∀ s ∈ baseFilter e, (s : Set X).Infinite := by
  intro s hs hf
  exact (hf.preimage (point_inj e zeroLabel).injOn).notMem_hyperfilter
    (Ultrafilter.mem_map.mp hs)

theorem base_orbit :
    ¬ (range (fun w : Perm X => (baseFilter e).map w)).Countable := by
  let V (r : Label) := (baseFilter e).map (relabel e r)
  have mem (r : Label) : branch e r ∈ V r := by
    apply Ultrafilter.mem_map.mpr
    apply Ultrafilter.mem_map.mpr
    apply Filter.mem_of_superset (Filter.univ_mem)
    exact fun n _ => ⟨n, (relabel_point e r n).symm⟩
  have hi : Injective V := by
    intro r s h
    have hs := mem s
    rw [← h] at hs
    by_contra hrs
    have hm : branch e r ∩ branch e s ∈ V r := Filter.inter_mem (mem r) hs
    exact base_free e _ (Ultrafilter.mem_map.mp hm)
      ((branch_inter e r s hrs).preimage (relabel e r).injective.injOn)
  intro hc
  have hct : (univ : Set Label).Countable :=
    by
      apply (hc.preimage hi).mono
      intro r _
      exact Set.mem_range_self (relabel e r)
  have : Countable Label := countable_univ_iff.mp hct
  obtain ⟨f,hf⟩ := exists_surjective_nat Label
  obtain ⟨i,hi'⟩ := hf (fun i => ¬ f i i)
  exact iff_not_self (iff_of_eq (congrFun hi' i))

theorem code_exists (X : Type) [Countable X] : ∃ c : Perm X → Label, Injective c := by
  obtain ⟨a,ha⟩ := exists_injective_nat (X × X)
  refine ⟨fun p n => ∃ x, a (x,p x) = n, ?_⟩
  intro p q h
  ext x
  have hx : ∃ y, a (y, q y) = a (x, p x) :=
    (congrFun h (a (x,p x))).mp ⟨x, rfl⟩
  obtain ⟨y,hy⟩ := hx
  obtain ⟨rfl,hp⟩ := Prod.mk.inj (ha hy)
  exact hp.symm

end Bergman
