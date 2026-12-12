import Kourovka1324.Base

open Filter Topology Set
noncomputable section
namespace K1324
universe u

/-- An invariant ultrafilter concentrates on the fixed points.  A maximal
independent set of moved points and its two translates cover the moved set. -/
private theorem fixed_large {X : Type u} (p : Ultrafilter X) (f : X → X) (hinj : Function.Injective f)
    (hp : Ultrafilter.map f p = p) : {x | f x = x} ∈ p := by
  classical
  let S : Set (Set X) := {s | ∀ x ∈ s, f x ∉ s}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ s ∈ S, ∀ t ∈ c, t ⊆ s := by
    intro c hc h
    refine ⟨⋃₀ c, ?_, fun _ ht => Set.subset_sUnion_of_mem ht⟩
    intro x hx hfx
    obtain ⟨A, hA, hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨B, hB, hfx⟩ := Set.mem_sUnion.mp hfx
    rcases h.total hA hB with hAB | hBA
    · exact hc hB x (hAB hx) hfx
    · exact hc hA x hx (hBA hfx)
  obtain ⟨A, hA⟩ := zorn_subset S hchain
  have hAp : A ∉ p := by
    intro h
    have hh : f ⁻¹' A ∈ p := Ultrafilter.mem_map.mp (hp.symm ▸ h : A ∈ Ultrafilter.map f p)
    obtain ⟨x,hx,hfx⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (show A ∈ (p : Filter X) from h) hh)
    exact hA.1 x hx hfx
  have hi : f '' A ∉ p := by
    intro h
    have hh : f ⁻¹' (f '' A) ∈ p :=
      Ultrafilter.mem_map.mp (hp.symm ▸ h : f '' A ∈ Ultrafilter.map f p)
    obtain ⟨x,hx,hfx⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (show Aᶜ ∈ (p : Filter X) from Ultrafilter.compl_mem_iff_notMem.mpr hAp) hh)
    obtain ⟨y,hy,hxy⟩ := hfx
    exact hx (hinj hxy ▸ hy)
  have hpre : f ⁻¹' A ∉ p := fun h => hAp (hp ▸ (Ultrafilter.mem_map.mpr h : A ∈ Ultrafilter.map f p))
  change ∀ᶠ x in (p : Filter X), f x = x
  filter_upwards [show Aᶜ ∈ (p : Filter X) from Ultrafilter.compl_mem_iff_notMem.mpr hAp,
    show (f '' A)ᶜ ∈ (p : Filter X) from Ultrafilter.compl_mem_iff_notMem.mpr hi,
    show (f ⁻¹' A)ᶜ ∈ (p : Filter X) from Ultrafilter.compl_mem_iff_notMem.mpr hpre] with x hx hi hf
  by_contra hne
  apply hx
  apply hA.le_of_ge (y := insert x A) _ (Set.subset_insert x A)
  · exact Set.mem_insert _ _
  intro y hy hfy
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact (Set.mem_insert_iff.mp hfy).elim hne hf
  · exact (Set.mem_insert_iff.mp hfy).elim (fun he => hi ⟨y, hy, he⟩) (hA.1 y hy)

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private abbrev Near (G : Type u) [Group G] [TopologicalSpace G] :=
  {p : Ultrafilter G // (p : Filter G) ≤ 𝓝 (1 : G)}

private def conjNear (g : G) (p : Near G) : Near G :=
  ⟨Ultrafilter.map (MulAut.conj g) p.val, by
    rw [Ultrafilter.coe_map]
    refine (Filter.map_mono p.property).trans ?_
    have hc : Continuous (MulAut.conj g : G → G) := by
      change Continuous (fun x : G => g * x * g⁻¹)
      fun_prop
    simpa [Filter.Tendsto] using hc.tendsto (1 : G)⟩

private theorem conjNear_one (p : Near G) : conjNear 1 p = p := by
  apply Subtype.ext
  change Ultrafilter.map (MulAut.conj (1 : G)) p.val = p.val
  simp

private theorem conjNear_mul (g h : G) (p : Near G) :
    conjNear (g * h) p = conjNear g (conjNear h p) := by
  apply Subtype.ext
  change Ultrafilter.map (MulAut.conj (g * h)) p.val =
    Ultrafilter.map (MulAut.conj g) (Ultrafilter.map (MulAut.conj h) p.val)
  rw [Ultrafilter.map_map, map_mul]
  rfl

private def conjAction (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    G →* Equiv.Perm (Near G) where
  toFun g :=
    { toFun := conjNear g
      invFun := conjNear g⁻¹
      left_inv := fun p => by rw [← conjNear_mul, inv_mul_cancel, conjNear_one]
      right_inv := fun p => by rw [← conjNear_mul, mul_inv_cancel, conjNear_one] }
  map_one' := Equiv.ext conjNear_one
  map_mul' g h := Equiv.ext (conjNear_mul g h)

theorem boolKernel (hf : Few G) : ∃ K : Subgroup G, K.FiniteIndex ∧ Central K := by
  classical
  let : Fintype (Near G) := hf.fintype
  refine ⟨(conjAction G).ker, Subgroup.finiteIndex_ker _, ?_⟩
  intro t
  have ht : conjAction G t.val = 1 := t.property
  have hev : ∀ᶠ v in 𝓝 (1 : G), t.val * v = v * t.val := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro p hp
    have hfixed : Ultrafilter.map (MulAut.conj t.val) p = p :=
      congrArg (fun f : Equiv.Perm (Near G) => (f ⟨p, hp⟩).val) ht
    have h := fixed_large p (MulAut.conj t.val) (MulAut.conj t.val).injective hfixed
    change ∀ᶠ v in (p : Filter G), t.val * v = v * t.val
    filter_upwards [show {v | MulAut.conj t.val v = v} ∈ (p : Filter G) from h] with v hv
    exact mul_inv_eq_iff_eq_mul.mp hv
  have hsub := (continuous_subtype_val.tendsto (1 : (conjAction G).ker)).eventually hev
  exact hsub.mono fun _ hv => Subtype.ext hv

theorem allSq_of_finiteIndex [T2Space G] (K : Subgroup G) [K.FiniteIndex]
    (hK : Goal K) : AllSq G := by
  have := Subgroup.finiteIndex_of_le K.le_topologicalClosure
  have ho := K.topologicalClosure.isOpen_of_isClosed_of_finiteIndex K.isClosed_topologicalClosure
  obtain ⟨L, hL, _, hs⟩ := hK
  obtain ⟨U, hu, hEq⟩ := isOpen_induced_iff.mp hL
  have h1 : (1 : G) ∈ U := by
    change (1 : K) ∈ Subtype.val ⁻¹' U
    rw [hEq]
    exact L.one_mem
  have hclosed : IsClosed {x : G | x * x = 1} := isClosed_eq (continuous_id.mul continuous_id) continuous_const
  have hU : U ∩ (K : Set G) ⊆ {x : G | x * x = 1} := by
    rintro x ⟨hx,hxK⟩
    have hxL : (⟨x,hxK⟩ : K) ∈ (L : Set K) := by rw [← hEq]; exact hx
    exact congrArg Subtype.val (hs _ hxL)
  rw [Subgroup.topologicalClosure_coe] at ho
  exact Filter.mem_of_superset ((hu.inter ho).mem_nhds ⟨h1,subset_closure K.one_mem⟩)
    (hu.inter_closure.trans (closure_minimal hU hclosed))

end K1324
