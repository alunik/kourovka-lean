import ProdMin.Tower
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Topological factors of a tower

The discrete group at level `n` permutes the coordinates of a compact binary
cube. The semidirect product carries the product topology on the two factors.
-/

noncomputable section
namespace ProdMin.Tower

open Topology SemidirectProduct

abbrev Bit := Multiplicative (ZMod 2)

variable (D : Tower) (n : ℕ)

abbrev K := D.T n → Bit

def act : D.N n →* MulAut (D.K n) where
  toFun a :=
    { toFun := fun f t => f ((D.p n a).symm t)
      invFun := fun f t => f (D.p n a t)
      left_inv := by intro f; funext t; simp
      right_inv := by intro f; funext t; simp
      map_mul' := by intro f g; rfl }
  map_one' := by
    ext f t
    change f ((D.p n 1).symm t) = f t
    rw [map_one]
    rfl
  map_mul' a b := by
    ext f t
    change f ((D.p n (a * b)).symm t) = f ((D.p n b).symm ((D.p n a).symm t))
    rw [map_mul]
    rfl

@[simp] theorem act_apply (a : D.N n) (f : D.K n) (t : D.T n) :
    D.act n a f t = f ((D.p n a).symm t) := rfl

abbrev G := D.K n ⋊[D.act n] D.N n

instance instTopN : TopologicalSpace (D.N n) := ⊥

instance instDiscreteN : DiscreteTopology (D.N n) := ⟨rfl⟩

instance instTopG : TopologicalSpace (D.G n) :=
  TopologicalSpace.induced (fun x : D.G n => (x.left, x.right)) inferInstance

def homeoProd : D.G n ≃ₜ D.K n × D.N n where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

theorem continuous_left : Continuous (fun x : D.G n => x.left) :=
  (D.homeoProd n).continuous.fst

theorem continuous_right : Continuous (fun x : D.G n => x.right) :=
  (D.homeoProd n).continuous.snd

theorem continuous_G_iff {X : Type*} [TopologicalSpace X] {f : X → D.G n} :
    Continuous f ↔ Continuous (fun x => (f x).left) ∧ Continuous (fun x => (f x).right) :=
  ⟨fun h => ⟨(D.continuous_left n).comp h, (D.continuous_right n).comp h⟩,
    fun h => continuous_induced_rng.mpr (h.1.prodMk h.2)⟩

instance instT2G : T2Space (D.G n) :=
  (D.homeoProd n).isEmbedding.t2Space

instance instLCG : LocallyCompactSpace (D.G n) := by
  let : LocallyCompactSpace (D.N n) :=
    ⟨fun x _ h => ⟨{x}, (isOpen_discrete _).mem_nhds rfl,
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds h), isCompact_singleton⟩⟩
  exact (D.homeoProd n).locallyCompactSpace_iff.mpr inferInstance

theorem continuous_act : Continuous (fun u : D.N n × D.K n => D.act n u.1 u.2) := by
  refine continuous_prod_of_discrete_left.mpr fun a => continuous_pi fun t => ?_
  exact continuous_apply ((D.p n a).symm t)

instance instTopologicalGroupG : IsTopologicalGroup (D.G n) where
  continuous_mul := by
    have h₁ := D.continuous_left n
    have h₂ := D.continuous_right n
    refine (D.continuous_G_iff n).mpr ⟨?_, ?_⟩
    · exact (h₁.comp continuous_fst).mul ((D.continuous_act n).comp
        ((h₂.comp continuous_fst).prodMk (h₁.comp continuous_snd)))
    · exact (h₂.comp continuous_fst).mul (h₂.comp continuous_snd)
  continuous_inv := by
    refine (D.continuous_G_iff n).mpr ⟨?_, (D.continuous_right n).inv⟩
    exact (D.continuous_act n).comp
      ((D.continuous_right n).inv.prodMk (D.continuous_left n).inv)

end ProdMin.Tower
