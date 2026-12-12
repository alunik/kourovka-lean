import K2180.GenericSystem

/-! The new marked tuple is locally a word on every generic orbit.
The open union of all inputs has a single nowhere dense frontier, so
countably many accumulating occurrences cause no extra assumption. -/

noncomputable section
namespace K2180.Generic
open Set Filter Topology Function Ports History TopologicalSpace Correction

variable {α ι κ : Type} {d : ℕ} {C : κ → Chart} {f : Env ι} {x y : ℝ}
  {B : Copies α ι} {s : Tuple d} {a : Fin d} {p : ι → Line} {g k : ℝ → ℝ}

def Realizes (C : κ → Chart) (f : Env ι) (x : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ w : Code κ ι, (f,x) ∈ (w.run C).source ∧
    ∀ᶠ y in 𝓝 x, w.run C (f,y) = (f,g y)

theorem Realizes.orbit (h : Realizes C f x g) : g x ∈ Orbit C f x := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw,he.self_of_nhds⟩

theorem Realizes.congr (h : Realizes C f x g) (e : ∀ᶠ y in 𝓝 x, g y = k y) :
    Realizes C f x k := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw,by filter_upwards [he,e] with y hy hy'; rw [hy,hy']⟩

theorem Realizes.comp (hk : Realizes C f (g x) k) (hg : Realizes C f x g)
    (hc : ContinuousAt g x) : Realizes C f x (k ∘ g) := by
  obtain ⟨u,hu,he⟩ := hg
  obtain ⟨v,hv,he'⟩ := hk
  refine ⟨.join u v, ⟨hu,?_⟩, ?_⟩
  · change u.run C (f,x) ∈ (v.run C).source
    rwa [he.self_of_nhds]
  · filter_upwards [he,hc.eventually he'] with y hy hy'
    change v.run C (u.run C (f,y)) = _
    rw [hy]
    exact hy'

lemma Realizes.symm {u : Line} (h : Realizes C f (u.symm y) u) :
    Realizes C f y u.symm := by
  obtain ⟨w,hw,he⟩ := h
  have hy := (w.run C).map_source hw
  rw [he.self_of_nhds,OrderIso.apply_symm_apply] at hy
  refine ⟨.rev w,hy,?_⟩
  have hs := (w.run C).open_source.eventually_mem hw
  have ht : Continuous (fun z : ℝ => (f,u.symm z)) := continuous_const.prodMk u.symm.continuous
  filter_upwards [(ht.tendsto y).eventually hs,(u.symm.continuous.tendsto y).eventually he]
    with z hz hz'
  rw [OrderIso.apply_symm_apply] at hz'
  exact hz' ▸ (w.run C).left_inv hz

theorem Regular.same (h : Regular C f x) (hg : Realizes C f x g) (hk : Realizes C f x k)
    (e : g x = k x) : ∀ᶠ y in 𝓝 x, g y = k y := by
  obtain ⟨u,hu,he⟩ := hg
  obtain ⟨v,hv,he'⟩ := hk
  have h' := h.fiber_germ (orbit_self C f x) u v hu hv
    (by rw [he.self_of_nhds,he'.self_of_nhds,e])
  filter_upwards [he,he',h'] with y hy hy' h''
  rwa [hy,hy'] at h''

def inputSet (B : Copies α ι) : Set ℝ := {y | Recursion.Hit B.input y}

lemma input_open (B : Copies α ι) : IsOpen (inputSet B) := by
  have eq : inputSet B = ⋃ j, range (B.input j) := by
    ext y
    rw [mem_iUnion]
    rfl
  rw [eq]
  exact isOpen_iUnion fun j => (B.input j).open_range

lemma input_thin (B : Copies α ι) : IsNowhereDense (frontier (inputSet B)) := by
  apply isClosed_frontier.isNowhereDense_iff.mpr
  rw [← frontier_compl]
  exact interior_frontier (input_open B).isClosed_compl

theorem modified_germ (C : κ → Chart) {A : Line} (h : Carries B A p)
    (f : Env ι) (hy : y ∉ frontier (inputSet B)) :
    Realizes (portSystem C B A) f y (modify B A p (assigned f)) := by
  by_cases hb : Recursion.Hit B.input y
  · obtain ⟨j,z,rfl⟩ := hb
    let u : Code (Labels α κ) ι := .fixed (.inr (.inl j))
    let v : Code (Labels α κ) ι := .fixed (.inr (.inr j))
    let D := portSystem C B A
    have hh (t : ℝ) : (f,t) ∈ (u.run D).source := ⟨mem_univ _,openChart_source _ _⟩
    have hi (t : ℝ) : (u.run D).symm (f,B.input j t) = (f,t) :=
      (u.run D).left_inv (hh t)
    refine ⟨.join (.rev u) (.join (.vary (B.place j)) v),
      ⟨(u.run D).map_source (hh z),?_⟩,?_⟩
    · change (u.run D).symm (f,B.input j z) ∈
        ((Code.join (.vary (B.place j)) v).run D).source
      rw [hi]
      exact ⟨mem_univ _,mem_univ _,openChart_source _ _⟩
    · filter_upwards [(B.input j).open_range.eventually_mem ⟨z,rfl⟩] with t ht
      obtain ⟨r,rfl⟩ := ht
      change v.run D (useVar (B.place j) ((u.run D).symm (f,B.input j r))) = _
      rw [hi,h.changed]
      rfl
  · have hn : y ∉ closure (inputSet B) :=
      fun hy' => hy ⟨hy',fun he => hb (interior_subset he)⟩
    refine ⟨.fixed (.inl (.inr ())),⟨mem_univ _,mem_univ _⟩,?_⟩
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hn] with t ht
    rw [h.off _ (fun h' => ht (subset_closure h'))]
    rfl



def Good (s : Tuple d) (a : Fin d) (B : Copies α ι) (C : κ → Chart)
    (f : Env ι) (x : ℝ) : Prop :=
  Regular (system s a C B) f x ∧
    Disjoint (Orbit (system s a C B) f x) (frontier (inputSet B))

theorem good_exists [Countable α] [Countable ι] [Countable κ]
    (s : Tuple d) (a : Fin d) (B : Copies α ι) (C : κ → Chart) :
    ∃ f x, Good s a B C f x := by
  obtain ⟨f,hf⟩ := generic_exists (ι := ι) (system s a C B)
    (fun _ : Unit => frontier (inputSet B)) (fun _ => input_thin _)
  obtain ⟨x,hx,hx'⟩ := (dense_of_mem_residual hf).nonempty
  exact ⟨f,x,hx,(hx' ()).disjoint⟩

lemma input_germ (s : Tuple d) (a : Fin d) (B : Copies α ι) (C : κ → Chart)
    (f : Env ι) (x : ℝ) (j : α) :
    Realizes (system s a C B) f x (B.input j) :=
  ⟨.fixed (.inr (.inl j)),⟨mem_univ _,openChart_source _ _⟩,Eventually.of_forall fun _ => rfl⟩

theorem Good.letter (hg : Good s a B C f x) (h : Carries B (s a) p)
    (hy : y ∈ Orbit (system s a C B) f x) (b : Fin d) :
    Realizes (system s a C B) f y (marked s a B p f b) := by
  by_cases he : b = a
  · subst b
    rw [marked,Function.update_self]
    exact modified_germ _ h f (disjoint_left.mp hg.2 hy)
  · rw [marked,Function.update_of_ne he]
    exact ⟨.fixed (.inl (.inl (.inl b))),⟨mem_univ _,mem_univ _⟩,Eventually.of_forall fun _ => rfl⟩

theorem Good.signed_letter (i : ι) (hg : Good s a B C f x) (h : Carries B (s a) p)
    (hy : y ∈ Orbit (system s a C B) f x) (b : Fin d × Bool) :
    Realizes (system s a C B) f y (signed (marked s a B p f) b) := by
  rcases b with ⟨b,_|_⟩
  · let t := marked s a B p f b
    have hz : y ∈ Orbit (system s a C B) f (t.symm y) := by
      have h' := (marked_passage h C f i x b (t.symm y)).orbit
      change t (t.symm y) ∈ Orbit _ _ _ at h'
      rwa [OrderIso.apply_symm_apply] at h'
    exact Realizes.symm (hg.letter h (orbit_trans hy (orbit_symm hz)) b)
  · exact hg.letter h hy b

theorem Good.word (hg : Good s a B C f x) (h : Carries B (s a) p)
    (j : α) (w : Word d) : Realizes (system s a C B) f x
      ((eval (marked s a B p f) w : Line) ∘ B.input j) := by
  rw [apply_eval]
  induction w with
  | nil => exact input_germ _ _ _ _ _ _ _
  | cons b w ih =>
    exact (hg.signed_letter (B.place j) h ih.orbit b).comp ih
      (((run (signed (marked s a B p f)) w).continuous.comp (B.input j).cont).continuousAt)

end K2180.Generic
