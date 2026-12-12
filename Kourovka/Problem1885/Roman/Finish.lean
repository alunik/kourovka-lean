import Roman.Descent
import Roman.Lift

/-! The radical quotient has no nontrivial abelian normal subgroup. -/

namespace Roman

open Subgroup
universe u
variable {G : Type u} [Group G] [Group.IsSolvable G]

lemma power_in_layer (ic : IC G) (o : OrbitLaw G)
    (oq : ∀ N : Subgroup G, ∀ [N.Normal], Noeth N → OrbitLaw (G ⧸ N))
    (A : Subgroup (G ⧸ radical G)) [A.Normal] [IsMulCommutative A]
    (x : G ⧸ radical G) (hx : x ∈ A) (t : G) :
    ∃ n : ℕ, 0 < n ∧ Commute ((QuotientGroup.mk' (radical G) t)^n) x := by
  let q := QuotientGroup.mk' (radical G)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (radical G) x
  let T := closure (Set.range fun i : ℤ => (q t)^i * q a * ((q t)^i)⁻¹)
  have ht : T.FG := shifts_fg ic o oq A a t hx
  have e : T ≤ A := by
    apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact Normal.conj_mem _ hx _
  have ht' : (zpowers t).FG :=
    (Subgroup.fg_iff _).mpr ⟨{t},(zpowers_eq_closure _).symm,Set.finite_singleton _⟩
  obtain ⟨S,hs,hmap,hnorm⟩ := invariant_lift A T ht e (zpowers t) ht' (by
    rintro _ ⟨i,rfl⟩
    rw [map_zpow]
    exact (normalizer (T : Set (G ⧸ radical G))).zpow_mem (orbit_normalizer (q a) (q t)) i)
  have hm : q a ∈ S.map q := by
    rw [hmap]
    exact subset_closure (Set.mem_range.mpr ⟨0,by simp⟩)
  obtain ⟨y,hy,he⟩ := hm
  obtain ⟨N,nN,hN,heN⟩ := commuting_lift A S (hs S le_rfl) (hmap.le.trans e)
  have hsn : t ∈ normalizer ((S ⊔ N : Subgroup G) : Set G) :=
    inf_normalizer_le_normalizer_sup S N
      ⟨hnorm (mem_zpowers t), subset_normalizer_of_normal (Set.mem_univ t)⟩
  let f := QuotientGroup.mk' N
  have : IsMulCommutative (S.map f) := heN N le_rfl
  obtain ⟨m,hp,hc⟩ := commute_orbit (oq N hN) (S.map f) (f y) (f t)
    ⟨y,hy,rfl⟩ (normalizer_lift S N t hsn)
  refine ⟨m,hp,?_⟩
  change Commute ((q t)^m) (q a)
  rw [← he]
  exact commute_pow_down hN y t m hc

lemma finish [Group.FG G] (ic : IC G) (o : OrbitLaw G)
    (oq : ∀ N : Subgroup G, ∀ [N.Normal], Noeth N → OrbitLaw (G ⧸ N)) :
    VA G := by
  have ht : radical G = ⊤ := by
    apply eq_top_iff.mpr
    intro a _
    by_contra h
    have ne : QuotientGroup.mk' (radical G) a ≠ 1 := by
      intro he
      have hm := MonoidHom.mem_ker.mpr he
      rw [QuotientGroup.ker_mk'] at hm
      exact h hm
    have : Nontrivial (G ⧸ radical G) := ⟨_,_,ne⟩
    obtain ⟨A,hn,ha,hne⟩ := exists_abnormal_layer (Q := G ⧸ radical G)
    exact hne (collapse A (power_in_layer ic o oq A))
  obtain ⟨N,_,hn,hN⟩ := cover_subgroup (Group.fg_def.mp (inferInstance : Group.FG G)) ht.ge
  obtain ⟨n,hder⟩ := Group.IsSolvable.solvable (G := G)
  have pi : GroupStep.PI.{u} := by
    intro H _ _ _
    exact periodic_index
  exact GroupStep.va_induction pi o (fun S => hn S (le_top.trans hN)) n hder

end Roman
