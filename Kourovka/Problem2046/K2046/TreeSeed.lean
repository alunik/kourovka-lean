import Mathlib

noncomputable section
namespace K2046
open TopologicalSpace

abbrev C := Fin 3
abbrev V := {l : List C // l.IsChain (· ≠ ·)}
def root : V := ⟨[], .nil⟩

/-- Cross an edge of colour i, cancelling immediate backtracking. -/
def step (x : V) (i : C) : V :=
  if h : x.1.head? = some i then ⟨x.1.tail, x.2.tail⟩
  else ⟨i :: x.1, by
    rcases x with ⟨_ | ⟨j,l⟩, hx⟩
    · exact .singleton _
    · exact List.isChain_cons_cons.mpr ⟨fun e => h (congrArg some e.symm), hx⟩⟩

def Adj (x y : V) := ∃ i, step x i = y

def AutT : Subgroup (Equiv.Perm V) where
  carrier := {g | ∀ x y, Adj x y ↔ Adj (g x) (g y)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {g h} hg hh x y => (hh x y).trans (hg (h x) (h y))
  inv_mem' := by
    intro g hg x y
    simpa using (hg (g⁻¹ x) (g⁻¹ y)).symm

abbrev L := ↥AutT

def K : Subgroup L where
  carrier := {g | g.1 root = root}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g.1 (h.1 root) = root
    exact (congrArg g.1 hh).trans hg
  inv_mem' := by
    intro g hg
    exact g.1.symm_apply_eq.mpr (Eq.symm hg)

@[simp] lemma mem_K (g : L) : g ∈ K ↔ g.1 root = root := Iff.rfl

def vertexMap (g : L) (v : V) : V := g.1 v
instance : TopologicalSpace L := TopologicalSpace.induced vertexMap inferInstance

theorem vertexMap_embedding : Topology.IsEmbedding vertexMap where
  eq_induced := rfl
  injective := by
    intro g h e
    exact Subtype.ext (Equiv.ext (congrFun e))

instance : T2Space L := vertexMap_embedding.t2Space
instance : SecondCountableTopology L := vertexMap_embedding.secondCountableTopology

theorem continuous_L_iff {A : Type*} [TopologicalSpace A] {f : A → L} :
    Continuous f ↔ ∀ x, Continuous fun a => (f a).1 x :=
  continuous_induced_rng.trans continuous_pi_iff

theorem continuous_vertex (v : V) : Continuous fun g : L => g.1 v :=
  continuous_L_iff.mp continuous_id v

theorem continuous_vertex_pair : Continuous fun t : L × V => t.1.1 t.2 := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_prod_of_discrete_right]
  exact (continuous_vertex t.2).continuousAt

instance : IsTopologicalGroup L where
  continuous_mul := by
    refine continuous_L_iff.mpr fun v => ?_
    exact continuous_vertex_pair.comp (continuous_fst.prodMk ((continuous_vertex v).comp continuous_snd))
  continuous_inv := by
    refine continuous_L_iff.mpr fun v => ?_
    rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_isOpen_fiber]
    intro w
    change IsOpen {g : L | g.1.symm v = w}
    simp only [Equiv.symm_apply_eq, eq_comm (a := v)]
    exact (isOpen_discrete ({v} : Set V)).preimage (continuous_vertex w)

lemma open_K : IsOpen (K : Set L) :=
  (isOpen_discrete ({root} : Set V)).preimage (continuous_vertex root)

end K2046
