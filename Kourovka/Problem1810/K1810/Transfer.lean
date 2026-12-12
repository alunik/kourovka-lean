import K1810.VertexAct

set_option autoImplicit false
namespace K1810
variable {G H : Type} [Group G] [Group H]

/-! A homomorphism transports all of the local test provided that its action
on the two conjugacy classes in the test is injective. -/

theorem three_transfer {α β : Type} (f : α → β) (s : Set α) (hf : Set.InjOn f s) :
    Three (f '' s) ↔ Three s := by
  constructor
  · rintro ⟨i, j, k, hij, hjk, hik, he⟩
    obtain ⟨a, ha, rfl⟩ : i ∈ f '' s := by rw [he]; simp
    obtain ⟨b, hb, rfl⟩ : j ∈ f '' s := by rw [he]; simp
    obtain ⟨c, hc, rfl⟩ : k ∈ f '' s := by rw [he]; simp
    refine ⟨a, b, c, (hf.ne_iff ha hb).mp hij, (hf.ne_iff hb hc).mp hjk,
      (hf.ne_iff ha hc).mp hik, ?_⟩
    ext z
    constructor
    · intro hz
      have h := Set.mem_image_of_mem f hz
      rw [he] at h
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, hf.eq_iff hz ha,
        hf.eq_iff hz hb, hf.eq_iff hz hc] using h
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl) <;> assumption
  · rintro ⟨a,b,c,hab,hbc,hac,he⟩
    have ha : a ∈ s := by rw [he]; simp
    have hb : b ∈ s := by rw [he]; simp
    have hc : c ∈ s := by rw [he]; simp
    refine ⟨f a, f b, f c, (hf.ne_iff ha hb).mpr hab, (hf.ne_iff hb hc).mpr hbc,
      (hf.ne_iff ha hc).mpr hac, ?_⟩
    simp only [he, Set.image_insert_eq, Set.image_singleton]

private theorem transfer_orb_sub (X I : Subgroup G) : orb X I ⊆ orb ⊤ I := by
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g, Subgroup.mem_top _, rfl⟩

theorem orb_map_image (f : G →* H) (X I : Subgroup G) :
    orb (X.map f) (I.map f) = Subgroup.map f '' (orb X I) := by
  ext J
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨act x I, ⟨x, hx, rfl⟩, act_map f x I⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, Subgroup.mem_map_of_mem f hx, (act_map f x I).symm⟩

theorem moves_map_iff (f : G →* H) (X I : Subgroup G)
    (hi : Set.InjOn (Subgroup.map f) (orb ⊤ I)) :
    Moves (X.map f) (I.map f) ↔ Moves X I := by
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩, h⟩
    refine ⟨x,hx,fun e => h ?_⟩
    rw [← act_map, e]
  · rintro ⟨x,hx,h⟩
    refine ⟨f x, Subgroup.mem_map_of_mem f hx, ?_⟩
    rw [← act_map]
    exact (hi.ne_iff ⟨x, Subgroup.mem_top _, rfl⟩ (orb_self ⊤ I)).mpr h

private theorem transfer_orb_mem {I A X : Subgroup G} (hA : A ∈ orb X I) (x y : G) :
    act x (act y A) ∈ orb ⊤ I :=
  orb_trans (transfer_orb_sub X I hA) ⟨x*y, Subgroup.mem_top _, act_mul x y A⟩

theorem partner_map_iff (f : G →* H) (B I J : Subgroup G)
    (hb : Set.InjOn (Subgroup.map f) (orb ⊤ B)) :
    Partner (B.map f) (I.map f) (J.map f) ↔ Partner B I J := by
  unfold Partner
  rw [orb_map_image, orb_map_image,
    hb.image_eq_image_iff (transfer_orb_sub I B) (transfer_orb_sub J B)]
  apply and_congr_right
  intro _
  constructor
  · intro h A hA i hi j hj
    apply hb (transfer_orb_mem hA i j) (transfer_orb_mem hA j i)
    rw [act_map, act_map, act_map, act_map]
    exact h (A.map f) (Set.mem_image_of_mem _ hA) (f i) (Subgroup.mem_map_of_mem f hi)
      (f j) (Subgroup.mem_map_of_mem f hj)
  · rintro h _ ⟨A,hA,rfl⟩ _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    simpa only [act_map] using congrArg (Subgroup.map f) (h A hA i hi j hj)

private theorem transfer_test (f : G →* H) (X B I : Subgroup G)
    (hb : Set.InjOn (Subgroup.map f) (orb ⊤ B))
    (hi : Set.InjOn (Subgroup.map f) (orb ⊤ I)) :
    (Three (orb (X.map f) (I.map f)) ∧
      ∃ J ∈ orb (X.map f) (I.map f), Partner (B.map f) (I.map f) J) ↔
    (Three (orb X I) ∧ ∃ J ∈ orb X I, Partner B I J) := by
  rw [orb_map_image, three_transfer _ _ (hi.mono (transfer_orb_sub X I))]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_, ⟨J,hJ,rfl⟩, hp⟩
    exact ⟨J,hJ,(partner_map_iff f B I J hb).mp hp⟩
  · rintro ⟨J,hJ,hp⟩
    exact ⟨J.map f, Set.mem_image_of_mem _ hJ, (partner_map_iff f B I J hb).mpr hp⟩

/-- A surviving vertex has the same conjugacy class, point by point, under the map. -/
theorem map_inj_orb [Finite G] (f : G →* H) {I : Subgroup G} (hI : Vert I)
    (hne : I.map f ≠ ⊥) : Set.InjOn (Subgroup.map f) (orb ⊤ I) := by
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ heq
  refine (vert_act hI x).map_inj (vert_act hI y) f ?_ heq
  rw [act_map]
  intro h
  have h' := congrArg (act (f x)⁻¹) h
  rw [act_inv] at h'
  exact hne (h'.trans (by simp [act]))

private theorem transfer_nontrivial {B I : Subgroup G} (hm : Moves I B) : I ≠ ⊥ := by
  rintro rfl
  obtain ⟨x,hx,h⟩ := hm
  rw [Subgroup.mem_bot] at hx
  exact h (hx ▸ act_one B)

theorem le_of_moves [Finite G] (X : Subgroup G) (hn : X.Normal) {I : Subgroup G}
    (hi : Vert I) (hm : Moves X I) : I ≤ X := by
  let _ : X.Normal := hn
  let f := QuotientGroup.mk' X
  have hk : f.ker = X := QuotientGroup.ker_mk' X
  by_contra h
  have hne : I.map f ≠ ⊥ := by rwa [Ne, Subgroup.map_eq_bot_iff, hk]
  have m := (moves_map_iff f X I (map_inj_orb f hi hne)).mpr hm
  exact transfer_nontrivial m ((X.map_eq_bot_iff).mpr hk.ge)

/-- The local condition descends through surjections. -/
theorem good_quot [Finite G] (f : G →* H) (hf : Function.Surjective f)
    (h : Good G) : Good H := by
  intro B I hB hI _ _ hm hm'
  obtain ⟨B, hb, rfl⟩ := vert_lift f hf hB
  obtain ⟨I, hi, rfl⟩ := vert_lift f hf hI
  have ib := map_inj_orb f hb hB.2.1
  have ii := map_inj_orb f hi hI.2.1
  have m := (moves_map_iff f I B ib).mp hm
  rw [← Subgroup.map_top_of_surjective f hf] at hm' ⊢
  have m' := (moves_map_iff f ⊤ I ii).mp hm'
  exact (transfer_test f ⊤ B I ib ii).mpr (h B I hb hi le_top le_top m m')

/-- The test at a vertex lifts whenever that vertex survives in a good image. -/
theorem good_lift [Finite G] (f : G →* H) (hf : Function.Surjective f)
    (h : Good H) {B I : Subgroup G} (hB : Vert B) (hI : Vert I)
    (hne : B.map f ≠ ⊥) (hm : Moves I B) (hm' : Moves ⊤ I) :
    Three (orb ⊤ I) ∧ ∃ J ∈ orb ⊤ I, Partner B I J := by
  have ib := map_inj_orb f hB hne
  have m := (moves_map_iff f I B ib).mpr hm
  have hin := transfer_nontrivial m
  have ii := map_inj_orb f hI hin
  have m' := (moves_map_iff f ⊤ I ii).mpr hm'
  apply (transfer_test f ⊤ B I ib ii).mp
  rw [Subgroup.map_top_of_surjective f hf] at m' ⊢
  exact h _ _ (hB.map f hf hne) (hI.map f hf hin) le_top le_top m m'

/-- Transfer between the ambient version of the test and the intrinsic version. -/
theorem goodIn_iff (X : Subgroup G) (hX : X.IsSubnormal) : GoodIn X ↔ Good X := by
  have he : (⊤ : Subgroup X).map X.subtype = X := by
    rw [Subgroup.map_top, Subgroup.range_subtype]
  have hs : X.subtype.range.IsSubnormal := by rwa [Subgroup.range_subtype]
  have hv := vert_map_iff X.subtype X.subtype_injective hs
  have hi (I : Subgroup X) :
      Set.InjOn (Subgroup.map X.subtype) (orb ⊤ I) :=
    (Subgroup.map_injective X.subtype_injective).injOn
  constructor
  · intro h B I hB hI _ _ hm hm'
    have m := (moves_map_iff X.subtype I B (hi B)).mpr hm
    have m' := (moves_map_iff X.subtype ⊤ I (hi I)).mpr hm'
    apply (transfer_test X.subtype ⊤ B I (hi B) (hi I)).mp
    rw [he] at m' ⊢
    exact h _ _ ((hv B).mpr hB) ((hv I).mpr hI)
      (Subgroup.map_subtype_le B) (Subgroup.map_subtype_le I) m m'
  · intro h B I hB hI hBX hIX hm hm'
    let B' := B.subgroupOf X
    let I' := I.subgroupOf X
    have eb : B'.map X.subtype = B := Subgroup.map_subgroupOf_eq_of_le hBX
    have ei : I'.map X.subtype = I := Subgroup.map_subgroupOf_eq_of_le hIX
    have hb : Vert B' := (hv B').mp (eb.symm ▸ hB)
    have hii : Vert I' := (hv I').mp (ei.symm ▸ hI)
    have m := moves_map_iff X.subtype I' B' (hi B')
    have m' := moves_map_iff X.subtype ⊤ I' (hi I')
    rw [ei,eb] at m
    rw [he,ei] at m'
    have r := (transfer_test X.subtype ⊤ B' I' (hi B') (hi I')).mpr
      (h B' I' hb hii le_top le_top (m.mp hm) (m'.mp hm'))
    rwa [he,eb,ei] at r

end K1810

