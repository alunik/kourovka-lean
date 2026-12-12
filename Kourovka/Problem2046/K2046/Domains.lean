import K2046.Lamps
import K2046.Tree
import K2046.Lattice

noncomputable section
namespace K2046

def edgeK : Subgroup L where
  carrier := {g | g ∈ K ∧ g.1 (step root 0) = step root 0}
  one_mem' := ⟨K.one_mem,rfl⟩
  mul_mem' := fun {g h} hg hh => ⟨K.mul_mem hg.1 hh.1,(congrArg g.1 hh.2).trans hg.2⟩
  inv_mem' := fun {g} hg => ⟨K.inv_mem hg.1,g.1.symm_apply_eq.mpr hg.2.symm⟩

lemma compact_edgeK : IsCompact (edgeK : Set L) :=
  compact_K.inter_right (isClosed_singleton.preimage (continuous_vertex (step root 0)))

lemma open_edgeK : IsOpen (edgeK : Set L) :=
  open_K.inter ((isOpen_discrete ({step root 0} : Set V)).preimage (continuous_vertex (step root 0)))

lemma edgeK_trivial {d : B} (hd : d ∈ D) (he : d ∈ pointGroup edgeK) : d = 1 := by
  obtain ⟨hl,hr⟩ := (mem_pointGroup _ _).mp he
  have h : d.right⁻¹ ∈ edgeK := edgeK.inv_mem hr
  apply D_trivial hd
  apply inv_eq_one.mp
  refine prescribed_ext (h.1 : d.right⁻¹.1 root = root) ?_ ?_
  · intro v
    rw [← (mem_D _).mp hd v, hl, parity_one]
    rfl
  · have hh : d.right⁻¹.1 (step root 0) = step root 0 := h.2
    rw [map_step, show d.right⁻¹.1 root = root from h.1] at hh
    rw [localPerm_one]
    exact step_injective _ hh

/-- Root and edge data remove the threefold ambiguity in the parity graph. -/
lemma target_parity (p : V → ZMod 2) (g : L) :
    ∃ l : L, (∀ v, parity l v = p v) ∧ l * g ∈ edgeK := by
  let t := translate (g.1 root)
  have ht : t ∈ W := translate_mem _
  have he : t.1 root = g.1 root := translate_root _
  let j := localPerm g root 0
  obtain ⟨σ, hs, hj⟩ := permParity_exists j 0 (p (t.1 root))
  obtain ⟨r, hr, hp, hσ⟩ := prescribe_perm root (fun x => p (t.1 x)) σ hs.symm
  have h₀ : t.1.symm (g.1 root) = root := t.1.symm_apply_eq.mpr he.symm
  refine ⟨r * t⁻¹, ?_, ?_⟩
  · intro v
    have hz : parity t⁻¹ v = 0 := by
      rw [parity, (mem_W _).mp (W.inv_mem ht) v, permParity_one]
    rw [parity_mul, hz, add_zero, hp]
    exact congrArg p (t.1.apply_symm_apply v)
  · constructor
    · change r.1 (t.1.symm (g.1 root)) = root
      rw [h₀,hr]
    · change r.1 (t⁻¹.1 (g.1 (step root 0))) = step root 0
      rw [map_step g, W_step (W.inv_mem ht), show t⁻¹.1 (g.1 root) = root from h₀,
        map_step, hr, hσ, hj]

lemma D_domain (g : B) : ∃! d : D, d.val⁻¹ * g ∈ pointGroup edgeK := by
  obtain ⟨l,hp,hk⟩ := target_parity g.left.toAdd g.right
  let d : D := ⟨⟨g.left,l⁻¹⟩, (mem_D _).mpr (by
    intro v
    change g.left.toAdd v = parity (l⁻¹)⁻¹ v
    rw [inv_inv,hp])⟩
  have hd : d.val⁻¹ * g ∈ pointGroup edgeK :=
    (coset_pointGroup _ _ _).mpr ⟨rfl,by simpa [d] using hk⟩
  refine ⟨d,hd,?_⟩
  intro a ha
  apply Subtype.ext
  apply (inv_mul_eq_one.mp ?_).symm
  apply edgeK_trivial (D.mul_mem (D.inv_mem d.2) a.2)
  have h := (pointGroup edgeK).mul_mem hd ((pointGroup edgeK).inv_mem ha)
  simpa [mul_assoc] using h

lemma pointGroup_compact {J : Subgroup L} (hJ : IsCompact (J : Set L)) :
    IsCompact (pointGroup J : Set B) :=
  hJ.image (show Continuous (SemidirectProduct.inr : L → B) from
    sd_continuous_mk shift continuous_const continuous_id)

lemma pointGroup_open {J : Subgroup L} (hJ : IsOpen (J : Set L)) :
    IsOpen (pointGroup J : Set B) := by
  have he : (pointGroup J : Set B) = {g : B | g.left = 1} ∩ {g : B | g.right ∈ J} :=
    Set.ext (mem_pointGroup J)
  rw [he]
  exact ((isOpen_discrete ({1} : Set M)).preimage (sd_continuous_left shift)).inter
    (hJ.preimage (sd_continuous_right shift))

theorem exactA : ExactDomain A (pointGroup K) :=
  ⟨pointGroup_compact compact_K,pointGroup_open open_K,A_domain⟩

theorem exactD : ExactDomain D (pointGroup edgeK) :=
  ⟨pointGroup_compact compact_edgeK,pointGroup_open open_edgeK,D_domain⟩

end K2046
