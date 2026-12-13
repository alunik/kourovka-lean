import K61.Classification

/-! Realization of the finite construction by an injective direct system. -/

namespace K61

universe u v

/-- The arrow test is unchanged on embedding both stages in a larger group. -/
theorem diag_map_iff {G : Type u} {T : Type v} [Group G] [Group T]
    (e : G →* T) (he : Function.Injective e) (H K : Subgroup G) :
    Diag (H.map e) (K.map e) ↔ Diag H K := by
  have hpow (x h : G) : e h ∈ Subgroup.zpowers (e x) ↔ h ∈ Subgroup.zpowers x := by
    rw [← e.map_zpowers, Subgroup.mem_map_iff_mem he]
  rw [diag_iff_sep, diag_iff_sep]
  constructor
  · rintro ⟨hle, hs⟩
    refine ⟨(Subgroup.map_le_map_iff_of_injective he).mp hle, ?_⟩
    intro x h ho
    obtain ⟨⟨_, k, hk, rfl⟩, hxk, hhk⟩ :=
      hs ⟨e x, Subgroup.mem_map_of_mem e x.property⟩ ⟨e h, Subgroup.mem_map_of_mem e h.property⟩
        (mt (hpow x h).mp ho)
    exact ⟨⟨k, hk⟩, Commute.of_map he hxk, fun hc => hhk (hc.map e)⟩
  · rintro ⟨hle, hs⟩
    refine ⟨Subgroup.map_mono hle, ?_⟩
    rintro ⟨_, x, hx, rfl⟩ ⟨_, h, hh, rfl⟩ ho
    obtain ⟨k, hxk, hhk⟩ := hs ⟨x, hx⟩ ⟨h, hh⟩ (mt (hpow x h).mpr ho)
    exact ⟨⟨e k, Subgroup.mem_map_of_mem e k.property⟩, hxk.map e,
      fun hc => hhk (Commute.of_map he hc)⟩

/-- The direct limit of any nonempty directed system of finite groups with
injective transitions satisfies the classification if each stage has a
retained transition to some later (possibly equal) stage. -/
theorem construct {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (F : ι → Type v) [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (f : ∀ i j, i ≤ j → F i →* F j) [DirectedSystem F (f · · ·)]
    (hf : ∀ i j h, Function.Injective (f i j h))
    (hd : ∀ i, ∃ j, ∃ h : i ≤ j, Diag (f i j h).range ⊤) :
    LocFin (DirectLimit F f) ∧ Weak (DirectLimit F f) := by
  let m : ∀ i, F i →* DirectLimit F f := fun i =>
    { toFun := fun x => ⟦⟨i, x⟩⟧
      map_one' := (DirectLimit.one_def i).symm
      map_mul' := fun x y => (DirectLimit.mul_def i x y).symm }
  have agree (i j : ι) (h : i ≤ j) : (m j).comp (f i j h) = m i := by
    ext x
    exact DirectLimit.mk_apply i j x h
  have inc {i j : ι} (h : i ≤ j) : (m i).range ≤ (m j).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f i j h x, DFunLike.congr_fun (agree i j h) x⟩
  apply (classification _).mpr
  refine ⟨Set.range (fun i => (m i).range), ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Set.finite_range (m i)
  · intro g
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk f g
    exact ⟨(m i).range, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨(m k).range, ⟨k, rfl⟩, inc hik, inc hjk⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, h, d⟩ := hd i
    have inj : Function.Injective (m j) := DirectLimit.mk_injective f hf j
    have dij := (diag_map_iff (m j) inj _ _).mpr d
    rw [MonoidHom.map_range, agree i j h, Subgroup.map_top] at dij
    exact ⟨(m j).range, ⟨j, rfl⟩, dij⟩

end K61
