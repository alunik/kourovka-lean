import Kourovka1751.Index

noncomputable section
open Filter Topology Set Cardinal
namespace K1751
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k : ℕ}

namespace Red

/-- A countable chain suffices. The color bound applies to the union even
when the union itself has the full cardinality of the ambient group. -/
theorem openLink (hb : ∀ J : Subgroup G, Bound J k)
    (J : ℕ → Subgroup G) (hm : Monotone J) :
    ∃ n, ∀ᶠ v in 𝓝 (1 : G), v ∈ J (n+1) → v ∈ J n := by
  classical
  by_contra hbad
  let K := iSup J
  have hex (x : K) : ∃ n, (x : G) ∈ J n :=
    (Subgroup.mem_iSup_of_directed hm.directed_le).mp x.property
  let color : K → Fin (k+1) := fun x =>
    ⟨(Nat.find (hex x) - 1) % (k+1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  obtain ⟨U,hu,⟨x,hx⟩,hc⟩ := hb K color
  obtain ⟨O,ho,heq⟩ := isOpen_induced_iff.mp hu
  have hxO : (x : G) ∈ O := by
    change x ∈ Subtype.val ⁻¹' O
    rwa [heq]
  have hnear : ∀ᶠ v in 𝓝 (1 : G), (x : G) * v ∈ O := by
    have ht : Continuous (fun v : G => (x : G) * v) := by fun_prop
    exact (ht.tendsto 1).eventually (ho.mem_nhds (by simpa using hxO))
  obtain ⟨n,hn⟩ := hex x
  have hit : ∀ i : Fin (k+1), ∃ y ∈ U, color y = i := by
    intro i
    let m := (n+1) * (k+1) + i.val
    have hnm : n ≤ m := by
      have hi : n+1 ≤ (n+1)*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      exact (Nat.le_succ n).trans (hi.trans (Nat.le_add_right _ _))
    obtain ⟨v,hv,hv',hv''⟩ : ∃ v : G, (x : G) * v ∈ O ∧ v ∈ J (m+1) ∧ v ∉ J m := by
      by_contra h
      apply hbad
      refine ⟨m, ?_⟩
      filter_upwards [hnear] with v hv
      exact fun hv' => Classical.byContradiction (fun hn => h ⟨v,hv,hv',hn⟩)
    have hxm := hm hnm hn
    have hxy : (x : G) * v ∈ J (m+1) :=
      (J (m+1)).mul_mem (hm (Nat.le_succ m) hxm) hv'
    let y : K := ⟨(x : G) * v, (le_iSup J (m+1)) hxy⟩
    have hy : (y : G) ∉ J m := by
      intro h
      have h' : (x : G)⁻¹ * ((x : G) * v) ∈ J m :=
        (J m).mul_mem ((J m).inv_mem hxm) h
      rw [inv_mul_cancel_left] at h'
      exact hv'' h'
    have hey : Nat.find (hex y) = m+1 := by
      apply (Nat.find_eq_iff _).mpr
      exact ⟨hxy, fun j hj h => hy (hm (Nat.le_of_lt_succ hj) h)⟩
    refine ⟨y, ?_, ?_⟩
    · rw [← heq]
      exact hv
    · apply Fin.ext
      change (Nat.find (hex y) - 1) % (k+1) = i.val
      rw [hey, Nat.add_sub_cancel]
      simp [m, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
  choose f hf he using hit
  exact hc f hf (fun i j hij => (he i).symm.trans (hij.trans (he j)))

/-- Enlarge a small subgroup to cover any further small set witnessing
failure of the relative neighborhood condition. -/
theorem maximalSmall (hu : ℵ₀ < #G) (hb : ∀ J : Subgroup G, Bound J k) :
    ∃ H : Subgroup G, #H < #G ∧ LocalBase H := by
  classical
  by_contra hbad
  let S := {H : Subgroup G // #H < #G}
  have hstep : ∀ H : S, ∃ L : S, H.val ≤ L.val ∧
      ¬ (∀ᶠ v in 𝓝 (1 : G), v ∈ L.val → v ∈ H.val) := by
    intro H
    have hn : ¬ LocalBase H.val := fun hl => hbad ⟨H.val,H.property,hl⟩
    unfold LocalBase at hn
    obtain ⟨J,hJ⟩ := not_forall.mp hn
    have hs : #J < #G := Classical.byContradiction fun h =>
      hJ (fun hlt => False.elim (h hlt))
    let L := Subgroup.closure ((H.val : Set G) ∪ (J : Set G))
    have hsmall : #L < #G := closure_small hu
      ((mk_union_le _ _).trans_lt (add_lt_of_lt hu.le H.property hs))
    refine ⟨⟨L,hsmall⟩, fun _ hx => Subgroup.subset_closure (Or.inl hx), ?_⟩
    intro h
    apply hJ
    intro _
    filter_upwards [h] with v hv
    exact fun hmem => hv (Subgroup.subset_closure (Or.inr hmem))
  choose F hF hnon using hstep
  let first : S := ⟨Subgroup.closure ∅, closure_small hu (by simpa using (aleph0_pos.trans hu))⟩
  let L : ℕ → S := Nat.rec first (fun _ H => F H)
  let J : ℕ → Subgroup G := fun n => (L n).val
  have hm : Monotone J := monotone_nat_of_le_succ (fun n => hF (L n))
  obtain ⟨n,hn⟩ := openLink hb J hm
  exact hnon (L n) hn

end Red

theorem smallBase [T2Space G] (hu : ℵ₀ < #G)
    (hb : ∀ J : Subgroup G, Bound J k) (hs : ∀ J : Subgroup G, #J < #G → Goal J) :
    ∃ B : Subgroup G, (B : Set G).Countable ∧ LocalBase B := by
  obtain ⟨H,hH,hlocal⟩ := Red.maximalSmall hu hb
  obtain ⟨C,ho,hc,-⟩ := hs H hH
  obtain ⟨U,hu',heq⟩ := isOpen_induced_iff.mp ho
  have h1 : (1 : G) ∈ U := by
    change (1 : H) ∈ Subtype.val ⁻¹' U
    rw [heq]
    exact C.one_mem
  refine ⟨C.map H.subtype, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hc.image _
  intro J hJ
  filter_upwards [hu'.mem_nhds h1, hlocal J hJ] with v hv hloc
  intro hmem
  let y : H := ⟨v,hloc hmem⟩
  have hy : y ∈ (C : Set H) := by rw [← heq]; exact hv
  exact ⟨y,hy,rfl⟩

end K1751
