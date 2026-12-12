import K914.Family

/-! Reduction to finite generation under factor operations and interchanges. -/
set_option autoImplicit false
namespace K914
universe u v
variable {G : Type u} [Group G] {D : Type v} [Group D] {ι : Type} {π : Set ℕ}
variable {F : ι → Subgroup G}

/-- A subgroup closed under taking coordinates of a product of two factors. -/
def Stable (F : ι → Subgroup G) (H : Subgroup G) : Prop :=
  ∀ i j, ∀ a ∈ F i, ∀ b ∈ F j, i ≠ j → a*b ∈ H → a ∈ H

def colors (F : ι → Subgroup G) : Set G := ⋃ i, (F i : Set G)

structure Seeded (F : ι → Subgroup G) (s : Set G) : Prop where
  finite : s.Finite
  pure : s ⊆ colors F
  gen (H : Subgroup G) : Stable F H → s ⊆ H → H = ⊤

theorem Seeded.map {s : Set G} (hs : Seeded F s) (f : G →* D)
    (hf : Function.Surjective f) : Seeded (fun i => (F i).map f) (f '' s) where
  finite := hs.finite.image f
  pure := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs.pure ha)
    exact Set.mem_iUnion.mpr ⟨i, a, hi, rfl⟩
  gen H hst hsub := by
    have hc := hs.gen (H.comap f) (by
      intro i j a ha b hb hij hab
      exact hst i j _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hij
        (by rw [← map_mul]; exact hab)) (fun a ha => hsub ⟨a,ha,rfl⟩)
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hf y
    exact (show x ∈ H.comap f from by rw [hc]; trivial)

theorem Family.finiteWitness (hfull : iSup F = ⊤)
    (hbad : ¬ LocalPi π (⊤ : Subgroup G)) :
    ∃ s : Set G, s.Finite ∧ s ⊆ colors F ∧ ¬ LocalPi π (Subgroup.closure s) := by
  classical
  have hw : ∀ x : G, ∃ s : Set G, s.Finite ∧ s ⊆ colors F ∧ x ∈ Subgroup.closure s := by
    intro x
    refine Subgroup.iSup_induction F (C := fun z =>
      ∃ s : Set G, s.Finite ∧ s ⊆ colors F ∧ z ∈ Subgroup.closure s)
      (show x ∈ iSup F from hfull.symm ▸ Subgroup.mem_top x) ?_ ?_ ?_
    · intro i a ha
      exact ⟨{a},Set.finite_singleton _,Set.singleton_subset_iff.mpr
        (Set.mem_iUnion.mpr ⟨i,ha⟩),Subgroup.subset_closure (Set.mem_singleton _)⟩
    · exact ⟨∅,Set.finite_empty,Set.empty_subset _,Subgroup.one_mem _⟩
    · rintro x y ⟨s,hs,he,hx⟩ ⟨t,ht,hf,hy⟩
      exact ⟨s ∪ t,hs.union ht,Set.union_subset he hf,(Subgroup.closure _).mul_mem
        (Subgroup.closure_mono Set.subset_union_left hx)
        (Subgroup.closure_mono Set.subset_union_right hy)⟩
  by_contra! h
  apply hbad
  intro t ht _
  choose f hf hs hm using hw
  let s := ⋃ x ∈ t, f x
  have hfin : s.Finite := ht.biUnion (fun x _ => hf x)
  have hle : s ⊆ colors F := Set.iUnion₂_subset fun x _ => hs x
  apply h s hfin hle t ht
  exact fun x hx => Subgroup.closure_mono (Set.subset_iUnion₂_of_subset x hx (Set.Subset.rfl)) (hm x)

def hull (F : ι → Subgroup G) (s : Set G) : Subgroup G :=
  sInf {H : Subgroup G | Stable F H ∧ s ⊆ H}

theorem hull_stable (F : ι → Subgroup G) (s : Set G) : Stable F (hull F s) := by
  intro i j a ha b hb hij hab
  exact Subgroup.mem_sInf.mpr fun H hH => hH.1 i j a ha b hb hij
    (Subgroup.mem_sInf.mp hab H hH)

theorem subset_hull (F : ι → Subgroup G) (s : Set G) : s ⊆ hull F s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ hH => hH.2 hx

theorem Family.cut (h : Family π F) {H : Subgroup G} (hH : Stable F H) :
    Family π (fun i => (F i).subgroupOf H) where
  ab i a ha b hb := Subtype.ext (h.ab i a ha b hb).eq
  torsion i a ha := PiElem.of_map H.subtype H.subtype_injective (h.torsion i a ha)
  swap := by
    intro i j b hb a ha
    by_cases hij : i = j
    · subst j
      exact ⟨a,ha,b,hb,Subtype.ext (h.ab i b hb a ha).eq⟩
    obtain ⟨a',ha',b',hb',he⟩ := h.swap i j b hb a ha
    have hg : a'*b' ∈ H := he ▸ H.mul_mem b.property a.property
    have hut := hH i j _ ha' _ hb' hij hg
    have hvt : b' ∈ H := by simpa using H.mul_mem (H.inv_mem hut) hg
    exact ⟨⟨a',hut⟩,ha',⟨b',hvt⟩,hb',Subtype.ext he⟩

theorem hull_seeded {s : Set G} (hs : s.Finite) (hc : s ⊆ colors F) :
    Seeded (fun i => (F i).subgroupOf (hull F s)) ((hull F s).subtype ⁻¹' s) where
  finite := hs.preimage (hull F s).subtype_injective.injOn
  pure := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc hx)
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  gen := by
    let H := hull F s
    intro K hst hsub
    have hst' : Stable F (K.map H.subtype) := by
      intro i j a ha b hb hij hab
      obtain ⟨z,hz,he⟩ := hab
      have hg : a*b ∈ H := he ▸ z.property
      have hat := hull_stable F s i j _ ha _ hb hij hg
      have hbt : b ∈ H := by simpa using H.mul_mem (H.inv_mem hat) hg
      refine ⟨⟨a,hat⟩,hst i j ⟨a,hat⟩ ha ⟨b,hbt⟩ hb hij ?_,rfl⟩
      exact (show z = (⟨a,hat⟩ : H)*⟨b,hbt⟩ from Subtype.ext he) ▸ hz
    have hle : H ≤ K.map H.subtype :=
      sInf_le (show K.map H.subtype ∈ {J : Subgroup G | Stable F J ∧ s ⊆ J} from
        ⟨hst',fun a ha => ⟨⟨a,subset_hull F s ha⟩,hsub (a := ⟨a,subset_hull F s ha⟩) ha,rfl⟩⟩)
    apply top_unique
    intro x _
    obtain ⟨z,hz,he⟩ := hle x.property
    exact (show z = x from Subtype.ext he) ▸ hz

theorem Seeded.full {s : Set G} (h : Seeded F s) : iSup F = ⊤ :=
  h.gen (iSup F) (fun i _ _ ha _ _ _ _ => le_iSup F i ha) (by
    intro a ha
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h.pure ha)
    exact le_iSup F i hi)

theorem Reduced.strip (h : Reduced π F) {k i : ι} {x a b : G} (hx : x ∈ F k)
    (ha : a ∈ F i) (hb : b ∈ rest F i) (he : Commute x (a*b)) : Commute x a := by
  by_cases hki : i = k
  · subst k
    exact h.ab i x hx a ha
  have hr := (rest F i).mul_mem ((rest F i).mul_mem hb (le_rest (Ne.symm hki) hx))
    ((rest F i).inv_mem hb)
  apply (h.fixed hki ha hx ?_).symm
  have hrep : a⁻¹*x*a = b*x*b⁻¹ := by
    calc
      _ = a⁻¹*(x*(a*b))*b⁻¹ := by group
      _ = _ := by rw [he.eq]; group
  rwa [hrep]

theorem Reduced.central (h : Reduced π F) {s : Set G} (hs : Seeded F s)
    {i j : ι} (hij : i ≠ j) {x : G} (hx : x ∈ F i)
    (hc : ∀ y ∈ s, Commute x y) : x = 1 := by
  have he : Subgroup.centralizer ({x} : Set G) = ⊤ := by
    apply hs.gen
    · intro k l a ha b hb hkl hab
      exact Subgroup.mem_centralizer_iff.mpr (by
        rintro _ rfl'
        rw [Set.mem_singleton_iff.mp rfl']
        exact (h.strip hx ha (le_rest hkl.symm hb)
          (Subgroup.mem_centralizer_iff.mp hab _ (Set.mem_singleton _))).eq)
    · intro y hy
      exact Subgroup.mem_centralizer_iff.mpr (by
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact (hc y hy).eq)
  apply h.kill j x
  intro y _
  have hy : y ∈ Subgroup.centralizer ({x} : Set G) := by rw [he]; trivial
  rw [← Subgroup.mem_centralizer_iff.mp hy _ (Set.mem_singleton _),mul_inv_cancel_right]
  exact le_rest hij hx
end K914
