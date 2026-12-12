import Kourovka1324.Base

open Filter Topology Set
noncomputable section
namespace K1324.CoverAux
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

omit [Group G] in
theorem sub {s t : Set G} (h : Covered t) (hst : s ⊆ t) : Covered s := by
  obtain ⟨D, hD, hc⟩ := h
  exact ⟨D, hD, fun x hx => hc x (hst hx)⟩

theorem count (s : Set G) (hc : s.Countable) : Covered s := by
  obtain ⟨d, hd⟩ := (hc.insert (1 : G)).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun i => {d i}, ?_, ?_⟩
  · intro i
    refine ⟨fun _ => univ, fun _ _ => ⟨isOpen_univ, mem_univ _⟩, ?_⟩
    intro z
    refine ⟨univ, univ_mem, ?_⟩
    intro x hx y hy _ _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  · intro x hx
    have : x ∈ range d := hd ▸ mem_insert_of_mem _ hx
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, rfl⟩

omit [Group G] in
theorem split (s : Set G) (S : ℕ → Set G) (hS : ∀ i, Covered (S i))
    (h : ∀ x ∈ s, ∃ i, x ∈ S i) : Covered s := by
  unfold Covered at hS
  choose D hD hc using hS
  refine ⟨fun n => D n.unpair.1 n.unpair.2, fun n => hD _ _, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := h x hx
  obtain ⟨j, hj⟩ := hc i x hi
  exact ⟨Nat.pair i j, by simpa using hj⟩

theorem fibers {s : Set G} (c : G → G)
    (h : ∀ x ∈ s, {y ∈ s | c y = c x}.Countable)
    (hs : ∀ t ⊆ s, InjOn c t → Covered t) : Covered s := by
  classical
  have hc (a : G) : ({y ∈ s | c y = a} : Set G).Countable := by
    by_cases he : ∃ x ∈ s, c x = a
    · obtain ⟨x, hx, rfl⟩ := he
      exact h x hx
    · exact (countable_empty : (∅ : Set G).Countable).mono fun x hx =>
        (he ⟨x, hx.1, hx.2⟩).elim
  choose d hd using fun a =>
    ((hc a).insert (1 : G)).exists_eq_range (insert_nonempty _ _)
  apply split s (fun i => {x ∈ s | d (c x) i = x})
  · intro i
    refine hs {x ∈ s | d (c x) i = x} (fun _ hx => hx.1) ?_
    intro x hx y hy hxy
    exact hx.2.symm.trans ((congrArg (fun a => d a i) hxy).trans hy.2)
  · intro x hx
    have hr : x ∈ range (d (c x)) := by
      rw [← hd]
      exact mem_insert_of_mem _ ⟨hx, rfl⟩
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, hx, hi⟩

variable [IsTopologicalGroup G]

theorem shrink {U : Set G} (h : U ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
    ∀ x ∈ V, ∀ y ∈ V, x⁻¹ * y ∈ U := by
  have h' : {p : G × G | p.1⁻¹ * p.2 ∈ U} ∈ 𝓝 ((1 : G), (1 : G)) := by
    have hc : Continuous (fun p : G × G => p.1⁻¹ * p.2) :=
      continuous_fst.inv.mul continuous_snd
    exact hc.continuousAt.preimage_mem_nhds (by simpa using h)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at h'
  obtain ⟨v, hv, w, hw, hsub⟩ := h'
  obtain ⟨V, hV, ho, h1⟩ := mem_nhds_iff.mp (inter_mem hv hw)
  exact ⟨V, ho, h1, fun _ hx _ hy => hsub (show (_, _) ∈ v ×ˢ w from
    ⟨(hV hx).1, (hV hy).2⟩)⟩

theorem tubes (φ : G → G) (hc : Continuous φ)
    {U : Set G} (hu : U ∈ 𝓝 (1 : G)) :
    ∃ T : G → Set G, (∀ x, IsOpen (T x) ∧ x ∈ T x) ∧
      ∀ z x y : G, (T z ∩ T x).Nonempty → (T z ∩ T y).Nonempty →
        (φ x)⁻¹ * φ y ∈ U := by
  obtain ⟨A, hA, h1A, ha⟩ := shrink hu
  obtain ⟨V, hV, h1V, hv⟩ := shrink (hA.mem_nhds h1A)
  refine ⟨fun x => {z | (φ z)⁻¹ * φ x ∈ V}, ?_, ?_⟩
  · intro x
    exact ⟨hV.preimage (hc.inv.mul continuous_const), by simpa using h1V⟩
  · rintro z x y ⟨v, hvz, hvx⟩ ⟨w, hwz, hwy⟩
    have hzx : (φ z)⁻¹ * φ x ∈ A := by
      simpa [mul_assoc] using hv _ hvz _ hvx
    have hzy : (φ z)⁻¹ * φ y ∈ A := by
      simpa [mul_assoc] using hv _ hwz _ hwy
    simpa [mul_assoc] using ha _ hzx _ hzy

theorem combine (φ : G → G) (hc : Continuous φ) (s : Set G) (key : G → G)
    {U : Set G} (hu : U ∈ 𝓝 (1 : G))
    (hsep : ∀ x ∈ s, ∀ y ∈ s, (φ x)⁻¹ * φ y ∈ U → key x = key y)
    (hcov : ∀ a, Covered {x ∈ s | key x = a}) : Covered s := by
  classical
  unfold Covered at hcov
  choose D hD hd using hcov
  have hde (a : G) (n : ℕ) := hD a n
  unfold Expanded at hde
  choose V hv hdisc using hde
  obtain ⟨T, ht, hT⟩ := tubes φ hc hu
  refine ⟨fun n => {x ∈ s | x ∈ D (key x) n}, ?_, ?_⟩
  · intro n
    refine ⟨fun x => T x ∩ V (key x) n x, ?_, ?_⟩
    · intro x hx
      exact ⟨(ht x).1.inter (hv _ n x hx.2).1, (ht x).2, (hv _ n x hx.2).2⟩
    intro z
    by_cases hex : ∃ x ∈ s, (T z ∩ T x).Nonempty
    · obtain ⟨x₀, hx₀, hi⟩ := hex
      obtain ⟨W, hw, hw'⟩ := hdisc (key x₀) n z
      refine ⟨T z ∩ W, inter_mem ((ht z).1.mem_nhds (ht z).2) hw, ?_⟩
      rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ ⟨u, hu₁, hu₂⟩ ⟨v, hv₁, hv₂⟩
      have ex := hsep x hx x₀ hx₀ (hT z x x₀ ⟨u, hu₁.1, hu₂.1⟩ hi)
      have ey := hsep y hy x₀ hx₀ (hT z y x₀ ⟨v, hv₁.1, hv₂.1⟩ hi)
      refine hw' x (ex ▸ hx') y (ey ▸ hy') ⟨u, hu₁.2, ?_⟩ ⟨v, hv₁.2, ?_⟩
      · rw [← ex]
        exact hu₂.2
      · rw [← ey]
        exact hv₂.2
    · refine ⟨T z, (ht z).1.mem_nhds (ht z).2, ?_⟩
      rintro x hx y hy ⟨v, hv₁, hv₂⟩ _
      exact (hex ⟨x, hx.1, v, hv₁, hv₂.1⟩).elim
  · intro x hx
    obtain ⟨n, hn⟩ := hd (key x) x ⟨hx, rfl⟩
    exact ⟨n, hx, hn⟩

end K1324.CoverAux
