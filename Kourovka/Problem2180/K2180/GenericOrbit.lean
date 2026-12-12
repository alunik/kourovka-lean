import K2180.GenericBaire

/-! Genericity propagates through partial charts. A countable family of
independent parameters can be supplied with pairwise disjoint orbits. -/

noncomputable section
namespace K2180.Generic
open Set Topology Filter Function TopologicalSpace

variable {κ ι : Type} {C : κ → Chart} {f : Env ι} {x y z : ℝ}

lemma Regular.germ (h : Regular C f x) (v w : Code κ ι)
    (hv : (f,x) ∈ (v.run C).source) (hw : (f,x) ∈ (w.run C).source)
    (he : v.run C (f,x) = w.run C (f,x)) :
    ∀ᶠ p in 𝓝 (f,x), v.run C p = w.run C p := by
  have hs : (f,x) ∈ ((v.run C).trans (w.run C).symm).source :=
    ⟨hv, show v.run C (f,x) ∈ (w.run C).target from he.symm ▸ (w.run C).map_source hw⟩
  have hl : (w.run C).symm (v.run C (f,x)) = (f,x) := by
    rw [he, (w.run C).left_inv hw]
  have ht := h (.join v (.rev w)) hs hl
  filter_upwards [ht, ((v.run C).continuousAt hv).eventually
    ((w.run C).open_target.eventually_mem (show v.run C (f,x) ∈ (w.run C).target
      from he.symm ▸ (w.run C).map_source hw))] with p hp hp'
  change (w.run C).symm (v.run C p) = p at hp
  exact ((w.run C).right_inv hp').symm.trans (congrArg (w.run C) hp)

/-- Orbit in the graph of defined arrows, evaluated at a fixed environment. -/
def Orbit (C : κ → Chart) (f : Env ι) (x : ℝ) : Set ℝ :=
  {y | ∃ w : Code κ ι, (f,x) ∈ (w.run C).source ∧ w.run C (f,x) = (f,y)}

lemma orbit_self (C : κ → Chart) (f : Env ι) (x : ℝ) : x ∈ Orbit C f x :=
  ⟨.nil, mem_univ _, rfl⟩

lemma orbit_symm (h : y ∈ Orbit C f x) : x ∈ Orbit C f y := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨.rev w, he ▸ (w.run C).map_source hw,
    show (w.run C).symm (f,y) = (f,x) by rw [← he, (w.run C).left_inv hw]⟩

lemma orbit_trans (h : y ∈ Orbit C f x) (k : z ∈ Orbit C f y) : z ∈ Orbit C f x := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨v,hv,hv'⟩ := k
  refine ⟨.join w v, ⟨hw,?_⟩, ?_⟩
  · change w.run C (f,x) ∈ (v.run C).source
    rwa [he]
  · change v.run C (w.run C (f,x)) = _
    rwa [he]

lemma Regular.propagate (h : Regular C f x) (k : y ∈ Orbit C f x) : Regular C f y := by
  obtain ⟨v,hv,he⟩ := k
  intro w hw ht
  have hs : (f,x) ∈ ((v.run C).trans (w.run C)).source :=
    ⟨hv, show v.run C (f,x) ∈ (w.run C).source from he.symm ▸ hw⟩
  have hl : w.run C (v.run C (f,x)) = v.run C (f,x) := by rw [he,ht]
  rw [← he, (v.run C).eventually_nhds _ hv]
  exact h.germ (.join v w) v hs hv hl

lemma Regular.fiber_germ (h : Regular C f x) (k : y ∈ Orbit C f x)
    (v w : Code κ ι) (hv : (f,y) ∈ (v.run C).source)
    (hw : (f,y) ∈ (w.run C).source) (he : v.run C (f,y) = w.run C (f,y)) :
    ∀ᶠ z in 𝓝 y, (v.run C (f,z)).2 = (w.run C (f,z)).2 := by
  have hc : Continuous (fun z : ℝ => (f,z)) := continuous_const.prodMk continuous_id
  exact ((hc.tendsto y).eventually ((h.propagate k).germ v w hv hw he)).mono
    fun _ hp => congrArg Prod.snd hp

lemma Avoids.disjoint {F : Set ℝ} (h : Avoids C f x F) : Disjoint (Orbit C f x) F := by
  apply Set.disjoint_left.mpr
  rintro y ⟨w, hw, he⟩ hy
  apply h w hw
  rw [he]
  exact hy

section
variable [Countable κ] [Countable ι]

theorem orbit_countable (C : κ → Chart) (f : Env ι) (x : ℝ) :
    (Orbit C f x).Countable := by
  apply (countable_range (fun w : Code κ ι => (w.run C (f,x)).2)).mono
  rintro y ⟨w, _, he⟩
  exact ⟨w, congrArg Prod.snd he⟩

theorem independent_points {P : ℝ → Prop} (hP : ∀ᶠ x in residual ℝ, P x)
    (C : κ → Chart) (f : Env ι) :
    ∃ p : ι → ℝ, (∀ i, P (p i)) ∧ Pairwise (fun i j => Disjoint (Orbit C f (p i)) (Orbit C f (p j))) := by
  have aux : ∀ s : Finset ℝ, (∀ x ∈ s, P x) → ∃ y, P y ∧ ∀ x ∈ s, y ∉ Orbit C f x := by
    intro s _
    have avoid : ∀ᶠ y in residual ℝ, ∀ x ∈ s, y ∉ Orbit C f x := by
      apply eventually_finset_ball.mpr
      intro x _
      have avoid' : ∀ᶠ y in residual ℝ, ∀ z ∈ Orbit C f x, y ≠ z := by
        apply (eventually_countable_ball (orbit_countable C f x)).mpr
        exact fun z _ => residual_of_dense_open isClosed_singleton.isOpen_compl
          (dense_compl_singleton z)
      exact avoid'.mono fun y hy hmem => hy y hmem rfl
    exact (dense_of_mem_residual (hP.and avoid)).nonempty
  obtain ⟨t,ht,hd⟩ := exists_seq_of_forall_finset_exists P (fun a b => b ∉ Orbit C f a) aux
  let _ := Encodable.ofCountable ι
  refine ⟨fun i => t (Encodable.encode i), fun i => ht _, ?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hy hz
  rcases lt_or_gt_of_ne (Encodable.encode_injective.ne hij) with h | h
  · exact hd _ _ h (orbit_trans hy (orbit_symm hz))
  · exact hd _ _ h (orbit_trans hz (orbit_symm hy))

theorem generic_family {ν : Type} [Countable ν] (C : κ → Chart)
    (F : ν → Set ℝ) (hF : ∀ n, IsNowhereDense (F n)) :
    ∃ (f : Env ι) (p : ι → ℝ),
      (∀ i, Regular C f (p i) ∧ ∀ n, Disjoint (Orbit C f (p i)) (F n)) ∧
      Pairwise (fun i j => Disjoint (Orbit C f (p i)) (Orbit C f (p j))) := by
  obtain ⟨f,hf⟩ := generic_exists (ι := ι) C F hF
  obtain ⟨p,hp,hdis⟩ := independent_points hf C f
  exact ⟨f,p,fun i => ⟨(hp i).1,fun n => ((hp i).2 n).disjoint⟩, hdis⟩

end
end K2180.Generic
