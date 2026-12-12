import Kourovka1751.Normal

/-! Finitely many ultrafilters on each length of escaping prefixes.
A large family would give a finite coloring contradicting the local bound.
The ambient family of ultrafilters converging to the identity need not be finite.
-/

noncomputable section
open Set Filter Topology
namespace K1751.Pfx
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
  [LinearOrder I] [OrderBot I] {B : Subgroup G}
  {R : Ranks G I B}

/-- Right multiplication below the cutoff preserves *every* shorter prefix. -/
def Stable (W : Words R) : Prop :=
  ∀ (a : I) (x h : G) (d : ℕ), R.r h ≤ a → d ≤ W.n a x →
    W.cut d (x * h) = W.cut d x

theorem stable [WellFoundedLT I] (R : Ranks G I B) : Stable (NF.words R) := by
  intro a x h d hh hd
  change d ≤ NF.num R a x at hd
  change NF.cut R d (x * h) = NF.cut R d x
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have hx : a < R.r x := lt_of_not_ge fun hle => by
      rw [(NF.num_zero R _ _).mpr hle] at hd
      omega
    have hr : NF.rest R (x * h) = NF.rest R x * h := by
      simp only [NF.rest, NF.rep_mul R _ _ (hh.trans_lt hx), mul_assoc]
    rw [NF.num_eq R a x hx] at hd
    rw [NF.cut, NF.cut, NF.rep_mul R _ _ (hh.trans_lt hx), hr,
      ih (NF.rest R x) (Nat.le_of_succ_le_succ hd)]

def Esc (W : Words R) (d : ℕ) (p : Ultrafilter G) : Prop :=
  (p : Filter G) ≤ 𝓝 (1 : G) ∧ ∀ a, ∀ᶠ y in (p : Filter G), d ≤ W.n a y

def images (W : Words R) (d : ℕ) : Set (Ultrafilter G) :=
  {q | ∃ p : Ultrafilter G, Esc W d p ∧ p.map (W.cut d) = q}

private theorem separation {α : Type u} {p q : Ultrafilter α} (h : p ≠ q) :
    ∃ S : Set α, S ∈ p ∧ S ∉ q := by
  by_contra! hn
  exact h (Ultrafilter.eq_of_le (f := q) (g := p) (fun _ hs => hn _ hs)).symm

/-- Distinguish every pair of image ultrafilters by a single binary test.
All tests together form a finite palette. -/
theorem finite_images [IsTopologicalGroup G] {k : ℕ} (hb : Bound G k)
    (W : Words R) (hs : Stable W) (d : ℕ) : (images W d).Finite := by
  classical
  by_contra hinf
  have hi : (images W d).Infinite := hinf
  let e := hi.natEmbedding _
  let q (i : Fin (k+1)) : Ultrafilter G := (e i.val).val
  have hq : Function.Injective q := fun _ _ h =>
    Fin.ext (e.injective (Subtype.ext h))
  have hp (i : Fin (k+1)) : ∃ p : Ultrafilter G, Esc W d p ∧ p.map (W.cut d) = q i :=
    (e i.val).property
  choose p hesc hmap using hp
  have sep (i j : Fin (k+1)) :
      ∃ S : Set G, S ∈ q i ∧ (i ≠ j → S ∉ q j) := by
    by_cases h : i = j
    · exact ⟨univ, Filter.univ_mem (f := (q i : Filter G)), fun hn => (hn h).elim⟩
    obtain ⟨S, h₁, h₂⟩ := separation (hq.ne h)
    exact ⟨S, h₁, fun _ => h₂⟩
  choose S hpos hneg using sep
  let c (x : G) (i j : Fin (k+1)) : Bool := decide (W.cut d x ∈ S i j)
  obtain ⟨U, ho, ⟨x, hx⟩, hU⟩ := hb c
  have hu : {y : G | y * x ∈ U} ∈ 𝓝 (1 : G) :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using ho.mem_nhds hx)
  have get (i : Fin (k+1)) :
      ∃ z ∈ U, ∀ j, W.cut d z ∈ S i j ∧ (j ≠ i → W.cut d z ∉ S j i) := by
    have all : ∀ᶠ y in (p i : Filter G), ∀ j,
        W.cut d y ∈ S i j ∧ (j ≠ i → W.cut d y ∉ S j i) := by
      apply Filter.eventually_all.mpr
      intro j
      have h₁ : S i j ∈ (p i).map (W.cut d) := by rw [hmap]; exact hpos i j
      have hh : ∀ᶠ y in (p i : Filter G), W.cut d y ∈ S i j := h₁
      by_cases he : j = i
      · exact hh.mono fun _ h => ⟨h, fun hn => (hn he).elim⟩
      have h₂ : (S j i)ᶜ ∈ (p i).map (W.cut d) := by
        rw [hmap]
        exact Ultrafilter.compl_mem_iff_notMem.mpr (hneg j i he)
      have h₂' : ∀ᶠ y in (p i : Filter G), W.cut d y ∉ S j i := h₂
      exact (hh.and h₂').mono fun _ h => ⟨h.1, fun _ => h.2⟩
    obtain ⟨y, hy, hlen, hyU⟩ :=
      (all.and (((hesc i).2 (R.r x)).and (eventually_mem_set.mpr ((hesc i).1 hu)))).exists
    exact ⟨y * x, hyU, by rw [hs _ _ _ _ le_rfl hlen]; exact hy⟩
  choose z hz htest using get
  apply hU z hz
  intro i j he
  by_contra hij
  have hsame : c (z i) i j = c (z j) i j :=
    congrFun (congrFun he i) j
  simp [c, (htest i j).1, (htest j i).2 hij] at hsame

/-- A set avoided by all escaping prefix images is avoided above some fixed
cutoff on an entire neighborhood of the identity. -/
theorem avoid_cut (W : Words R) (d : ℕ) (S : Set G)
    (ha : ∀ q ∈ images W d, S ∉ q) :
    ∃ a : I, ∀ᶠ g in 𝓝 (1 : G), d ≤ W.n a g → W.cut d g ∉ S := by
  let L (a : I) := 𝓟 {g : G | d ≤ W.n a g}
  have hdir : Directed (· ≥ ·) L := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    · exact Filter.principal_mono.mpr fun x h => le_trans h (W.mono (le_max_left _ _) x)
    · exact Filter.principal_mono.mpr fun x h => le_trans h (W.mono (le_max_right _ _) x)
  have hn : (W.cut d ⁻¹' S)ᶜ ∈ 𝓝 (1 : G) ⊓ ⨅ a, L a := by
    rw [Filter.mem_iff_ultrafilter]
    intro p hp
    have he : Esc W d p :=
      ⟨hp.trans inf_le_left, fun a => Filter.le_principal_iff.mp
        ((hp.trans inf_le_right).trans (iInf_le L a))⟩
    exact Ultrafilter.compl_mem_iff_notMem.mpr (ha _ ⟨p, he, rfl⟩)
  obtain ⟨U, hu, T, ht, ht'⟩ := Filter.mem_inf_iff_superset.mp hn
  obtain ⟨a, ha⟩ := (Filter.mem_iInf_of_directed hdir T).mp ht
  refine ⟨a, ?_⟩
  filter_upwards [hu] with x hx
  exact fun hh => ht' ⟨hx, Filter.mem_principal.mp ha hh⟩

end K1751.Pfx
