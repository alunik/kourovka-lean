import K345.Limit
namespace K345
open Subgroup
open scoped commutatorElement
variable {T : ℕ → Type} [∀ i, Group (T i)] (f : ∀ i, T i →* T (i+1))

theorem finite_character (U : Subgroup (UnionG f)) (r : ℕ) {x : UnionG f}
    (hx : x ∈ U.lowerCentralSeries r) :
    ∃ i, ∃ y ∈ (U.comap (incl f i)).lowerCentralSeries r, incl f i y = x := by
  let B := fun i => (incl f i).range ⊓ U
  have hm : Monotone B := fun _ _ h => inf_le_inf_right _ (incl_mono f h)
  have hdir (k : ℕ) : Directed (· ≤ ·) (fun i => (B i).lowerCentralSeries k) :=
    Monotone.directed_le (fun _ _ h => lowerCentralSeries_mono k (hm h))
  have hh (k : ℕ) : U.lowerCentralSeries k ≤ ⨆ i, (B i).lowerCentralSeries k := by
    induction k with
    | zero =>
      intro z hz
      obtain ⟨i,a,he⟩ := repr_exists f z
      exact (mem_iSup_of_directed (hdir 0)).mpr ⟨i, ⟨a,he⟩,hz⟩
    | succ k ih =>
      rw [lowerCentralSeries_succ, commutator_le]
      intro a ha b hb
      obtain ⟨i,hi⟩ := (mem_iSup_of_directed (hdir k)).mp (ih ha)
      obtain ⟨j,w,he⟩ := repr_exists f b
      have hj : b ∈ B j := ⟨⟨w,he⟩,hb⟩
      refine (mem_iSup_of_directed (hdir (k+1))).mpr ⟨max i j, ?_⟩
      exact commutator_mem_commutator
        (lowerCentralSeries_mono k (hm (le_max_left i j)) hi)
        (hm (le_max_right i j) hj)
  obtain ⟨i,hi⟩ := (mem_iSup_of_directed (hdir r)).mp (hh r hx)
  refine ⟨i,?_⟩
  change x ∈ ((U.comap (incl f i)).lowerCentralSeries r).map (incl f i)
  rw [Subgroup.map_lowerCentralSeries,Subgroup.map_comap_eq]
  exact hi

theorem fg_stage (H : Subgroup (UnionG f)) (hH : H.FG) : ∃ i, H ≤ (incl f i).range := by
  classical
  obtain ⟨s,rs,fs⟩ := (Subgroup.fg_iff H).mp hH
  have hs (t : Finset (UnionG f)) : ∃ i, ∀ x ∈ t, x ∈ (incl f i).range := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x t _ ih =>
      obtain ⟨i,a,he⟩ := repr_exists f x
      obtain ⟨j,hj⟩ := ih
      refine ⟨max i j, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact incl_mono f (le_max_left i j) (show y ∈ (incl f i).range from ⟨a,he⟩)
      · exact incl_mono f (le_max_right i j) (hj y hy)
  obtain ⟨i,hi⟩ := hs fs.toFinset
  rw [← rs]
  refine ⟨i, ?_⟩
  rw [Subgroup.closure_le]
  exact fun x h => hi x (fs.mem_toFinset.mpr h)

theorem union_locally_nilpotent (ht : ∀ i, Group.IsNilpotent (T i))
    (H : Subgroup (UnionG f)) (hH : H.FG) : Group.IsNilpotent H := by
  obtain ⟨i,hi⟩ := fg_stage f H hH
  have hT := ht i
  have hn : Group.IsNilpotent (incl f i).range :=
    Group.nilpotent_of_surjective _ (incl f i).rangeRestrict_surjective
  obtain ⟨k,hk⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries _).mp hn
  exact (Subgroup.isNilpotent_iff_lowerCentralSeries _).mpr
    ⟨k,bot_unique ((lowerCentralSeries_mono k hi).trans hk.le)⟩
end K345
