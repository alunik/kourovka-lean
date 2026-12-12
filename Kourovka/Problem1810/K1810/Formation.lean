import K1810.Pair
import K1810.Triples
import K1810.Transfer
import K1810.Statement

set_option autoImplicit false
namespace K1810
variable {G H K : Type} [Group G] [Group H] [Group K]

theorem good_subdirect [Finite G] (f : G →* H) (g : G →* K)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hd : f.ker ⊓ g.ker = ⊥) (hh : Good H) (hk : Good K) : Good G := by
  intro B I hB hI _ _ hm hm'
  by_cases h : B.map f = ⊥
  · have hn : B.map g ≠ ⊥ := by
      intro he
      have hl : B ≤ f.ker ⊓ g.ker :=
        le_inf ((B.map_eq_bot_iff).mp h) ((B.map_eq_bot_iff).mp he)
      exact hB.2.1 (le_bot_iff.mp (hd ▸ hl))
    exact good_lift g hg hk hB hI hn hm hm'
  · exact good_lift f hf hh hB hI h hm hm'

theorem vert_mem_orb {X I J : Subgroup G} (hi : Vert I) (hj : J ∈ orb X I) : Vert J := by
  obtain ⟨x,_,rfl⟩ := hj
  exact vert_act hi x

theorem good_product_aux [Finite G] {X Y B I : Subgroup G} (nx : X.Normal) (ny : Y.Normal)
    (ht : X ⊔ Y = ⊤) (gx : GoodIn X) (gy : GoodIn Y) (hb : Vert B) (hi : Vert I)
    (hm : Moves I B) (hx : Moves X I) :
    Three (orb ⊤ I) ∧ ∃ J ∈ orb ⊤ I, Partner B I J := by
  have ix := le_of_moves X nx hi hx
  obtain ⟨tx,J,hj,pj⟩ := gx B I hb hi (by
    apply le_of_moves X nx hb
    obtain ⟨i,hi',hne⟩ := hm
    exact ⟨i,ix hi',hne⟩) ix hm hx
  have h : orb Y I ⊆ orb X I := by
    by_cases hy : Moves Y I
    · have iy := le_of_moves Y ny hi hy
      obtain ⟨ty,L,hl,pl⟩ := gy B I hb hi (by
        apply le_of_moves Y ny hb
        obtain ⟨i,hi',hne⟩ := hm
        exact ⟨i,iy hi',hne⟩) iy hm hy
      have he := partner_unique (vert_mem_orb hi hj) (vert_mem_orb hi hl) hm pj pl
      subst L
      exact three_le_orb nx ty (pj.ne hi hm) hj hl
    · rintro _ ⟨y,hy',rfl⟩
      have h : act y I = I := by
        by_contra hn
        exact hy ⟨y,hy',hn⟩
      rw [h]; exact orb_self ..
  rw [join_orb nx ht h]
  exact ⟨tx,J,hj,pj⟩

theorem good_product [Finite G] (X Y : Subgroup G) (nx : X.Normal) (ny : Y.Normal)
    (ht : X ⊔ Y = ⊤) (gx : Good X) (gy : Good Y) : Good G := by
  rw [← goodIn_iff X nx.isSubnormal] at gx
  rw [← goodIn_iff Y ny.isSubnormal] at gy
  intro B I hb hi _ _ hm h
  by_cases hx : Moves X I
  · exact good_product_aux nx ny ht gx gy hb hi hm hx
  have hy : Moves Y I := by
    obtain ⟨g,hg,hne⟩ := h
    rw [← ht] at hg
    obtain ⟨x,hx',y,hy',rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    refine ⟨y,hy',fun he => hx ⟨x,hx',?_⟩⟩
    rwa [act_mul,he] at hne
  exact good_product_aux ny nx (sup_comm X Y ▸ ht) gy gx hb hi hm hy

theorem good_formation : IsFittingFormation Good where
  trivial := by
    intro B I hb
    exact (hb.2.1 (Subsingleton.elim _ _)).elim
  quotient f hf h := good_quot f hf h
  subdirect f g hf hg hd hh hk := good_subdirect f g hf hg hd hh hk
  normal X hn hg := (goodIn_iff X hn.isSubnormal).mp (good_normal X hn hg)
  product := good_product

end K1810
