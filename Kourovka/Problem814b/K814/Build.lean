import K814.Demand

namespace K814
open Set

private theorem iterate_stages (F : ℕ → Subgroup P → Subgroup P → Prop)
    {H : Subgroup P} (h : Stage H)
    (step : ∀ n U, Stage U → ∃ V, Stage V ∧ U ≤ V ∧ F n U V) :
    ∃ A, Stage A ∧ H ≤ A ∧ ∃ C : Set (Subgroup P), C.Nonempty ∧
      DirectedOn (· ≤ ·) C ∧ A = sSup C ∧
      (∀ U ∈ C, ∃ V, V ≤ A ∧ ∃ n, F n U V) ∧
      ∀ n, ∃ U ∈ C, ∃ V, V ≤ A ∧ F n U V := by
  classical
  let S := {U : Subgroup P // Stage U}
  have hs (n : ℕ) (U : S) : ∃ V : S, U.val ≤ V.val ∧ F n U.val V.val := by
    obtain ⟨V,hV,l,hf⟩ := step n U.val U.property
    exact ⟨⟨V,hV⟩,l,hf⟩
  choose next hn using hs
  let u : ℕ → S := Nat.rec ⟨H,h⟩ next
  let t := fun n => (u n).val
  have hu (n : ℕ) : t n ≤ t (n+1) ∧ F n (t n) (t (n+1)) := hn n (u n)
  have ht : Monotone t := monotone_nat_of_le_succ (fun n => (hu n).1)
  let C := range t
  have hnC : C.Nonempty := Set.range_nonempty _
  have hd : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
    exact ⟨_,mem_range_self (f := t) (max n m),ht (le_max_left _ _),ht (le_max_right _ _)⟩
  have hc : ∀ U ∈ C, Stage U := by
    rintro _ ⟨n,rfl⟩
    exact (u n).property
  have le (n : ℕ) : t n ≤ sSup C := le_sSup (mem_range_self n)
  refine ⟨sSup C,⟨?_,?_,ln_union C hnC hd (fun U hU => (hc U hU).ln)⟩,
    le 0,C,hnC,hd,rfl,?_,fun n => ⟨t n,mem_range_self n,t (n+1),le (n+1),(hu n).2⟩⟩
  · have ct : (⋃ n, (t n : Set P)).Countable :=
      Set.countable_iUnion fun n => Set.countable_coe_iff.mp (u n).property.ct
    apply (Set.countable_coe_iff (s := ((sSup C : Subgroup P) : Set P))).mpr
    apply ct.mono
    intro x hx
    obtain ⟨_,⟨n,rfl⟩,hx⟩ := (Subgroup.mem_sSup_of_directedOn hnC hd).mp hx
    exact mem_iUnion.mpr ⟨n,hx⟩
  · intro g hg
    obtain ⟨U,hU,hg⟩ := (Subgroup.mem_sSup_of_directedOn hnC hd).mp hg
    exact (hc U hU).free g hg
  · rintro _ ⟨n,rfl⟩
    exact ⟨_,le (n+1),n,(hu n).2⟩

def AllCharts (n : ℕ) : Set (Subgroup (FreeGroup (Fin n))) :=
  {N | ∃ (G : Type) (_ : Group G) (_ : Group.IsNilpotent G) (f : FreeGroup (Fin n) →* G), f.ker = N}

abbrev Request (H : Subgroup P) := Σ n : ℕ, (AllCharts n) × Finset (FreeGroup (Fin n) × H)

def labels {H : Subgroup P} {n : ℕ} (S : Finset (FreeGroup (Fin n) × H)) :=
  (fun w => (w.1, w.2.val)) '' (S : Set (FreeGroup (Fin n) × H))

def fill (H V : Subgroup P) : Prop :=
  ∀ n (N : Subgroup (FreeGroup (Fin n))) (T : Set (FreeGroup (Fin n) × P)),
    N ∈ AllCharts n → T.Finite → (∀ p ∈ T, p.2 ∈ H) →
    (∃ K, Stage K ∧ V ≤ K ∧ Realized K N T) → Realized V N T

private theorem one_round (cnt : ∀ n, (AllCharts n).Countable)
    (H : Subgroup P) (s : Stage H) :
    ∃ V, Stage V ∧ H ≤ V ∧ fill H V := by
  classical
  let := s.ct
  have (n : ℕ) : Countable (AllCharts n) := (cnt n).to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat (Option (Request H))
  let needs := fun (q : Option (Request H)) (V : Subgroup P) =>
    ∃ (w : Request H), q = some w ∧ Realized V w.2.1.val (labels w.2.2)
  let F := fun n (U V : Subgroup P) =>
    (∃ K, Stage K ∧ U ≤ K ∧ needs (e n) K) → needs (e n) V
  have hs : ∀ n U, Stage U → ∃ V, Stage V ∧ U ≤ V ∧ F n U V := by
    intro n U h
    by_cases h' : ∃ K, Stage K ∧ U ≤ K ∧ needs (e n) K
    · obtain ⟨K,hK,l,hq⟩ := h'
      exact ⟨K,hK,l,fun _ => hq⟩
    · exact ⟨U,h,le_rfl,fun z => (h' z).elim⟩
  obtain ⟨V,hV,l,C,_,_,rfl,_,done'⟩ := iterate_stages F s hs
  refine ⟨_,hV,l,?_⟩
  rintro n N T hN ht hp ⟨K,hK,lK,hk⟩
  let v : T → FreeGroup (Fin n) × H := fun p => (p.val.1,⟨p.val.2,hp p.val p.property⟩)
  let := ht.fintype
  let S := (Set.finite_range v).toFinset
  have hT : labels S = T := by
    ext x
    simp only [labels,S,Set.Finite.coe_toFinset,Set.mem_image,Set.mem_range]
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact p.property
    · intro hx
      exact ⟨v ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  let w : Request H := ⟨n,⟨N,hN⟩,S⟩
  obtain ⟨m,hm⟩ := he (some w)
  obtain ⟨U,hu,W,hw,hf⟩ := done' m
  have hh : Realized K N (labels S) := hT.symm ▸ hk
  obtain ⟨z,hz,hz'⟩ := hf ⟨K,hK,(le_sSup hu).trans lK,w,hm,hh⟩
  have eq : z = w := Option.some.inj (hz.symm.trans hm)
  subst z
  change Realized W N (labels S) at hz'
  rw [hT] at hz'
  obtain ⟨g,hg,hg',hg''⟩ := hz'
  exact ⟨g,hg,hg'.trans hw,hg''⟩

theorem build_ready (cnt : ∀ n, (AllCharts n).Countable) :
    ∃ H, Stage H ∧ Ready H := by
  have start : Stage ⊥ := by
    refine ⟨inferInstance,?_,inferInstance,fun B _ => inferInstance⟩
    intro g hg _ _
    exact Subgroup.mem_bot.mp hg
  obtain ⟨H,h,_,C,hn,hd,rfl,next',_⟩ :=
    iterate_stages (fun _ => fill) start (fun _ => one_round cnt)
  refine ⟨_,h,?_⟩
  rintro n N T hN ht hp ⟨K,hK,l,hk⟩
  let q : T → ↥(sSup C) := fun p => ⟨p.val.2,hp p.val p.property⟩
  let := ht.fintype
  obtain ⟨A,ha,hq⟩ := finite_stage C hn hd (range q) (Set.finite_range _)
  obtain ⟨V,hv,_,hf⟩ := next' A ha
  obtain ⟨g,hg,hg',hg''⟩ := hf n N T hN ht
    (fun p h' => hq (q ⟨p,h'⟩) (mem_range_self _)) ⟨K,hK,hv.trans l,hk⟩
  exact ⟨g,hg,hg'.trans hv,hg''⟩

end K814
