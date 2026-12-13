import K862.Defs

/-! The lower Vietoris limit of an ultrafilter of closed normal subgroups. -/

set_option autoImplicit false
open Set Filter Topology
universe u
namespace K862

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Every open neighborhood of this point meets a large family of the groups. -/
def Approximated (p : Ultrafilter (CN G)) (x : G) : Prop :=
  ∀ U : Set G, IsOpen U → x ∈ U → hit U ∈ p

variable {p : Ultrafilter (CN G)} {x y : G}

theorem not_approximated (hx : ¬ Approximated p x) :
    ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ hit U ∉ p := by
  by_contra h
  exact hx fun U ho hu => Classical.byContradiction fun hm => h ⟨U, ho, hu, hm⟩

private theorem Approximated.map (hx : Approximated p x) {f : G → G}
    (hf : Continuous f) (hm : ∀ K : CN G, ∀ a ∈ K.grp, f a ∈ K.grp) :
    Approximated p (f x) := by
  intro U ho hu
  apply Filter.mem_of_superset (f := (p : Filter (CN G)))
    (hx (f ⁻¹' U) (ho.preimage hf) hu)
  rintro K ⟨a, ha, haU⟩
  exact ⟨f a, hm K a ha, haU⟩

variable [IsTopologicalGroup G]

private theorem Approximated.mul (hx : Approximated p x) (hy : Approximated p y) :
    Approximated p (x * y) := by
  intro U ho hu
  have hn : (fun t : G × G => t.1 * t.2) ⁻¹' U ∈ 𝓝 (x, y) :=
    (ho.preimage continuous_mul).mem_nhds hu
  obtain ⟨A, B, hA, hxa, hB, hyb, hab⟩ := mem_nhds_prod_iff'.mp hn
  have h : hit A ∩ hit B ∈ (p : Filter (CN G)) := inter_mem (hx A hA hxa) (hy B hB hyb)
  apply Filter.mem_of_superset h
  rintro K ⟨⟨a, ha, haA⟩, b, hb, hbB⟩
  exact ⟨a * b, K.grp.mul_mem ha hb, hab (a := (a, b)) ⟨haA, hbB⟩⟩

/-- The pointwise lower limit is itself a closed normal subgroup. -/
def lowerLimit (p : Ultrafilter (CN G)) : CN G where
  grp :=
    { carrier := {x | Approximated p x}
      one_mem' := fun U _ h => Filter.univ_mem' (f := (p : Filter (CN G)))
        fun K => ⟨1, K.grp.one_mem, h⟩
      mul_mem' := fun hx hy => Approximated.mul hx hy
      inv_mem' := fun hx => Approximated.map hx continuous_inv
        fun K _ ha => K.grp.inv_mem ha }
  normal := ⟨fun x hx g => Approximated.map (f := fun a => g * a * g⁻¹) hx
    ((continuous_const.mul continuous_id).mul continuous_const)
    (fun K a ha => K.normal.conj_mem a ha g)⟩
  closed := by
    apply isClosed_of_closure_subset
    intro z hz U ho hu
    obtain ⟨a, ha, h⟩ := mem_closure_iff.mp hz U ho hu
    exact (show Approximated p a from h) U ho ha

theorem mem_lowerLimit : x ∈ (lowerLimit p).grp ↔ Approximated p x := Iff.rfl

/-- A compact set away from the lower limit is missed by a large family. -/
theorem compact_hit_notMem {C : Set G} (hc : IsCompact C)
    (haway : ∀ x ∈ C, x ∉ (lowerLimit p).grp) : hit C ∉ p := by
  refine hc.induction_on (p := fun D => hit D ∉ p) ?_ ?_ ?_ ?_
  · intro h
    obtain ⟨K, x, _, hx⟩ := Ultrafilter.nonempty_of_mem h
    exact hx
  · intro A B hab hB hA
    apply hB
    apply Filter.mem_of_superset (f := (p : Filter (CN G))) hA
    rintro K ⟨x, hx, ha⟩
    exact ⟨x, hx, hab ha⟩
  · intro A B hA hB h
    have hu : hit A ∪ hit B ∈ (p : Filter (CN G)) := by
      apply Filter.mem_of_superset h
      rintro K ⟨x, hx, ha | hb⟩
      · exact Or.inl ⟨x, hx, ha⟩
      · exact Or.inr ⟨x, hx, hb⟩
    exact (Ultrafilter.union_mem_iff.mp (show hit A ∪ hit B ∈ p from hu)).elim hA hB
  · intro x hx
    obtain ⟨U, ho, hu, hm⟩ := not_approximated (p := p) (x := x) (haway x hx)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu), hm⟩

end K862
