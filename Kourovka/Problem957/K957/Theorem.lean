import K957.Classification
import K957.Geometry

/-! Skiba's problem. The condition on the right of the equivalence is
formulated exclusively with finite groups, normal subgroups and epimorphisms. -/
namespace K957

variable {F x y z d : Set FG} {G : FG}

private theorem three_joins (hF : IsForm F) (hd : Distributive F)
    (hx : IsForm x) (hy : IsForm y) (hz : IsForm z)
    (xf : x ⊆ F) (yf : y ⊆ F) (zf : z ⊆ F)
    (xy : G ∈ join x y) (xz : G ∈ join x z) (yz : G ∈ join y z) :
    G ∈ gen ((x ∩ y) ∪ (x ∩ z) ∪ (y ∩ z)) := by
  let k := join x z ∩ join y z
  have hk := (form_join x z).inter (form_join y z)
  have kf : k ⊆ F := fun _ h => jLeast hF xf zf h.1
  have hg : G ∈ k ∩ join x y := ⟨⟨xz, yz⟩, xy⟩
  rw [hd x y k hx hy hk xf yf kf] at hg
  refine jLeast (gen_isForm _) ?_ ?_ hg
  · intro U h
    have hh : U ∈ x ∩ join y z := ⟨h.2, h.1.2⟩
    rw [hd y z x hy hz hx yf zf xf] at hh
    exact jLeast (gen_isForm _) (fun _ p => subset_gen _ (Or.inl (Or.inl p)))
      (fun _ p => subset_gen _ (Or.inl (Or.inr p))) hh
  · intro U h
    have hh : U ∈ y ∩ join x z := ⟨h.2, h.1.1⟩
    rw [hd x z y hx hz hy xf zf yf] at hh
    exact jLeast (gen_isForm _) (fun _ p => subset_gen _ (Or.inl (Or.inl ⟨p.2,p.1⟩)))
      (fun _ p => subset_gen _ (Or.inr p)) hh

private theorem pair_join {A B T : Subgroup G} [A.Normal] [B.Normal] [T.Normal]
    (h : A ⊓ B = T) :
    quotient G T ∈ join (gen {quotient G A}) (gen {quotient G B}) :=
  quotient_pair (form_join _ _) h
    (jLeft _ _ (subset_gen _ rfl)) (jRight _ _ (subset_gen _ rfl))

theorem necessary (hF : IsForm F) (hd : Distributive F) : GroupTest F := by
  intro G hg T A B C _ _ _ _ h
  have sub : ∀ (N : Subgroup G) [N.Normal], gen {quotient G N} ⊆ F := by
    intro N _
    exact gen_le hF (Set.singleton_subset_iff.mpr
      (hF.image (G := G) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hg))
  simp only [common, cover_eq_gen]
  exact three_joins hF hd (gen_isForm _) (gen_isForm _) (gen_isForm _)
    (sub A) (sub B) (sub C) (pair_join h.ab) (pair_join h.ac) (pair_join h.bc)

/-- A test certificate forbids a residual diagram with all three meets equal
and a group surviving outside the common meet. -/
private theorem collapse (test : GroupTest F)
    (hx : IsForm x) (hy : IsForm y) (hz : IsForm z)
    (xf : x ⊆ F) (yf : y ⊆ F) (hF : IsForm F)
    (xy : x ∩ y = d) (xz : x ∩ z = d) (yz : y ∩ z = d)
    (hG : G ∈ join x y) (h : G ∈ z) : G ∈ d := by
  obtain ⟨E, f, hf, hab, he⟩ := joined hG
  have hE : E ∈ F := jLeast hF xf yf he
  have hd : IsForm d := xy ▸ hx.inter hy
  have ab := res_inter hx hy E
  have ac := res_inter hx hz E
  have bc := res_inter hy hz E
  rw [xy] at ab
  rw [xz] at ac
  rw [yz] at bc
  apply hd.of_ker (G := E) f hf
  by_contra hn
  have hc := res_le_ker (G := E) f hf h
  have lt : res z E < res x E ⊔ res y E := by
    rw [← ab]
    exact lt_of_le_not_ge (ac.symm ▸ le_sup_right) (fun e => hn (e.trans hc))
  obtain ⟨T, hT, ht, tri⟩ := extract _ _ _ hab (ab.symm.trans ac) (ab.symm.trans bc) lt
  have cert := test E hE T _ _ _ tri
  simp only [common, cover_eq_gen] at cert
  have qa : gen {quotient E (res x E ⊔ T)} ⊆ x :=
    gen_le hx (Set.singleton_subset_iff.mpr (hx.quot le_sup_left))
  have qb : gen {quotient E (res y E ⊔ T)} ⊆ y :=
    gen_le hy (Set.singleton_subset_iff.mpr (hy.quot le_sup_left))
  have qc : gen {quotient E (res z E ⊔ T)} ⊆ z :=
    gen_le hz (Set.singleton_subset_iff.mpr (hz.quot le_sup_left))
  apply ht
  rw [← ab]
  apply res_le T
  refine gen_le hd ?_ cert
  rintro U ((u|u)|u)
  · rw [← xy]; exact ⟨qa u.1, qb u.2⟩
  · rw [← xz]; exact ⟨qa u.1, qc u.2⟩
  · rw [← yz]; exact ⟨qb u.1, qc u.2⟩

theorem sufficient (hF : IsForm F) (test : GroupTest F) : Distributive F := by
  intro x y z hx hy hz xf yf zf
  apply Set.Subset.antisymm
  · rintro G ⟨gz, gxy⟩
    let q := join (z ∩ x) (z ∩ y)
    let d := join q (x ∩ y)
    have hq : IsForm q := form_join _ _
    have hd : IsForm d := form_join _ _
    have qz : q ⊆ z := jLeast hz Set.inter_subset_left Set.inter_subset_left
    have df : d ⊆ F := jLeast hF (qz.trans zf) (Set.inter_subset_left.trans xf)
    have xy : x ∩ y ⊆ d := jRight _ _
    have zx : z ∩ x ⊆ d := (jLeft _ _).trans (jLeft _ _)
    have zy : z ∩ y ⊆ d := (jRight _ _).trans (jLeft _ _)
    have xy' : join d x ∩ join d y = d := by
      apply normalize_pair hx hy hd xy
      exact jLeast (form_join _ _)
        (jLeast (form_join _ _)
          (fun _ h => jRight _ _ ⟨h.2, zx h⟩) (fun _ h => jLeft _ _ h.2))
        (fun _ h => jLeft _ _ h.2)
    have xz' : join d x ∩ join d z = d := by
      apply normalize_pair hx hz hd (fun _ h => zx ⟨h.2, h.1⟩)
      exact jLeast (form_join _ _) (qz.trans (jLeft _ _))
        (fun _ h => jRight _ _ ⟨h.1, xy h⟩)
    have yz' : join d y ∩ join d z = d := by
      apply normalize_pair hy hz hd (fun _ h => zy ⟨h.2, h.1⟩)
      exact jLeast (form_join _ _) (qz.trans (jLeft _ _))
        (fun _ h => jRight _ _ ⟨h.2, xy h⟩)
    have gd : G ∈ d := collapse test (form_join _ _) (form_join _ _) (form_join _ _)
      (jLeast hF df xf) (jLeast hF df yf) hF xy' xz' yz'
      (jMono (jRight _ _) (jRight _ _) gxy) (jRight _ _ gz)
    have k : G ∈ join q (x ∩ y) ∩ z := ⟨gd, gz⟩
    rw [modular hq (hx.inter hy) hz qz] at k
    exact jLeast (x := q) (y := (x ∩ y) ∩ z) hq (Set.Subset.refl _) (fun _ h => jLeft (z ∩ x) (z ∩ y) ⟨h.2, h.1.1⟩) k
  · exact jLeast (hz.inter (form_join _ _))
      (fun _ h => ⟨h.1, jLeft _ _ h.2⟩) (fun _ h => ⟨h.1, jRight _ _ h.2⟩)

/-- Kourovka 9.57 (A. N. Skiba), all subformations with ordinary generation. -/
theorem skiba (F : Set FG) (hF : IsForm F) : Distributive F ↔ GroupTest F :=
  ⟨necessary hF, sufficient hF⟩

end K957
