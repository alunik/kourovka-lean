import Roman.Layer
import Roman.Stabilize
import Roman.Normalize
import Roman.FiniteOrbit

/-! Lifting a finitely generated invariant subgroup of the abelian layer
without assuming the whole kernel is finitely generated. -/

namespace Roman

open Subgroup

variable {G : Type*} [Group G]

lemma invariant_lift (A : Subgroup (G ⧸ radical G)) [IsMulCommutative A]
    (T : Subgroup (G ⧸ radical G)) (ht : T.FG) (ha : T ≤ A)
    (H : Subgroup G) (hh : H.FG)
    (he : ∀ g ∈ H, QuotientGroup.mk' (radical G) g ∈ normalizer (T : Set (G ⧸ radical G))) :
    ∃ S : Subgroup G, Noeth S ∧ S.map (QuotientGroup.mk' (radical G)) = T ∧
      H ≤ normalizer (S : Set G) := by
  let q := QuotientGroup.mk' (radical G)
  obtain ⟨L,hl,el⟩ := lift_generators q (QuotientGroup.mk'_surjective _) T ht
  have hh' : H ≤ normalizer ((L ⊔ radical G : Subgroup G) : Set G) := by
    have eq : T.comap q = L ⊔ radical G := by rw [← el,comap_map_eq,QuotientGroup.ker_mk']
    rw [← eq]
    exact fun g hg => comap_normalizes q T (he g hg)
  obtain ⟨N,n,hn,hN⟩ := stabilize L H hl hh hh'
  have em : (L ⊔ N).map q = T := by
    apply le_antisymm _ (by rw [← el]; exact map_mono le_sup_left)
    apply map_le_iff_le_comap.mpr
    rw [← el, comap_map_eq, QuotientGroup.ker_mk']
    exact sup_le_sup_left hn.le_radical _
  exact ⟨_,local_noeth A _ (hl.sup (hn _ le_rfl)) (map_le_iff_le_comap.mp (em.le.trans ha)),em,hN⟩

lemma normal_orbit_closure {Q : Type*} [Group Q] (q : G →* Q) (a : Q) (g : G) :
    q g ∈ normalizer ((closure (Set.range fun x : G => q x * a * (q x)⁻¹)) : Set Q) := by
  apply normalizer_le_normalizer_closure
  rw [mem_normalizer_iff_conj_image_eq]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨x,rfl⟩, rfl⟩
    exact ⟨g*x,by simp only [MulAut.conj_apply,map_mul,mul_inv_rev,mul_assoc, inv_mul_cancel_left]⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨g⁻¹*x,rfl⟩,by simp only [MulAut.conj_apply,map_mul,map_inv]; group⟩

lemma collapse [Group.FG G] [Group.IsSolvable G]
    (A : Subgroup (G ⧸ radical G)) [A.Normal] [IsMulCommutative A]
    (h : ∀ a ∈ A, ∀ g : G, ∃ n : ℕ, 0 < n ∧ Commute ((QuotientGroup.mk' (radical G) g)^n) a) :
    A = ⊥ := by
  let q := QuotientGroup.mk' (radical G)
  apply eq_bot_iff.mpr
  intro a ha
  let O := Set.range fun g : G => q g * a * (q g)⁻¹
  have hf : O.Finite := finite_conjugates q a (h a ha)
  have ht : closure O ≤ A := by
    apply (closure_le _).mpr
    rintro _ ⟨g,rfl⟩
    exact Normal.conj_mem _ ha _
  obtain ⟨S,hs,eq,hn⟩ := invariant_lift A (closure O)
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,hf⟩) ht ⊤ (Group.fg_def.mp inferInstance)
    (fun g _ => normal_orbit_closure q a g)
  have sn : S.Normal := normalizer_eq_top_iff.mp (top_unique hn)
  have hmem : a ∈ S.map q := by
    rw [eq]
    exact subset_closure (show a ∈ O from ⟨1,by simp⟩)
  obtain ⟨x,hx,rfl⟩ := hmem
  exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp (show x ∈ q.ker by rw [QuotientGroup.ker_mk']; exact hs.le_radical hx))

end Roman
