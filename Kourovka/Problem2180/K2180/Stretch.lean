import K2180.TransportTargets
import K2180.Recursion
import K2180.TransportSigned

namespace K2180.Windows
open Local Arena Transport Set
open K2179.Localized (Supported)
open Recursion (Chart small spare inner)
noncomputable section

def Inside (I : Set ℝ) (c : Chart) : Prop :=
  ∃ a b, Icc a b ⊆ I ∧ ∀ x, c x ∈ Icc a b

variable {c d : Chart} {l r : ℝ} {I : Set ℝ}

theorem Inside.sub (h : Inside I c) (x : ℝ) : c x ∈ I := by
  obtain ⟨_,_,k,h⟩ := h
  exact k (h x)

theorem Inside.comp (h : Inside I c) (d : Chart) : Inside I (c.comp d) := by
  obtain ⟨a,b,k,h⟩ := h
  exact ⟨a,b,k,fun x => h (d x)⟩

theorem Inside.interval (h : Inside (Ioo l r) c) :
    ∃ a b, l < a ∧ a < b ∧ b < r ∧ range c = Ioo a b := by
  obtain ⟨u,v,k,h⟩ := h
  have ub : BddAbove (range c) := ⟨v,by rintro _ ⟨x,rfl⟩; exact (h x).2⟩
  have lb : BddBelow (range c) := ⟨u,by rintro _ ⟨x,rfl⟩; exact (h x).1⟩
  have ne := range_nonempty c
  have eq : range c = Ioo (sInf (range c)) (sSup (range c)) := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩
      have aux (y z : ℝ) (hy : c y < c x) (hz : c x < c z) :
          c x ∈ Ioo (sInf (range c)) (sSup (range c)) :=
        ⟨(csInf_le lb (mem_range_self y)).trans_lt hy,hz.trans_le (le_csSup ub (mem_range_self z))⟩
      rcases c.sign with m|m
      · exact aux (x-1) (x+1) (m (by linarith)) (m (by linarith))
      exact aux (x+1) (x-1) (m (by linarith)) (m (by linarith))
    intro ht
    obtain ⟨a,ha,he⟩ := exists_lt_of_csInf_lt ne ht.1
    obtain ⟨b,hb,hf⟩ := exists_lt_of_lt_csSup ne ht.2
    exact c.convex.out ha hb ⟨he.le,hf.le⟩
  have uv : u ≤ v := (h 0).1.trans (h 0).2
  have hw := ne
  rw [eq] at hw
  obtain ⟨w,h₁,h₂⟩ := hw
  have hw := h₁.trans h₂
  refine ⟨_,_,(k (left_mem_Icc.mpr uv)).1.trans_le (le_csInf ne ?_),hw,
    (csSup_le ne ?_).trans_lt (k (right_mem_Icc.mpr uv)).2,eq⟩
  · rintro _ ⟨x,rfl⟩; exact (h x).1
  · rintro _ ⟨x,rfl⟩; exact (h x).2

theorem stretch (h : Inside (Ioo l r) c) (k : Inside (Ioo l r) d)
    (a : Aligned c d) : ∃ f : Line, Supported (Ioo l r) f ∧ ∀ x, f (c x) = d x := by
  obtain ⟨u,v,lu,uv,vr,hc⟩ := h.interval
  obtain ⟨s,t,ls,st,tr,hd⟩ := k.interval
  let i : ℝ ≃ Ioo u v := Equiv.ofBijective (fun x => ⟨c x,hc ▸ mem_range_self x⟩)
    ⟨fun _ _ e => c.inj (congrArg Subtype.val e),by
      rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ : x ∈ range c := hc.symm ▸ hx
      exact ⟨y,rfl⟩⟩
  let j : ℝ ≃ Ioo s t := Equiv.ofBijective (fun x => ⟨d x,hd ▸ mem_range_self x⟩)
    ⟨fun _ _ e => d.inj (congrArg Subtype.val e),by
      rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ : x ∈ range d := hd.symm ▸ hx
      exact ⟨y,rfl⟩⟩
  let e : Ioo u v ≃o Ioo s t := { i.symm.trans j with
    map_rel_iff' := by
      intro x y
      obtain ⟨x,rfl⟩ := i.surjective x
      obtain ⟨y,rfl⟩ := i.surjective y
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      change d x ≤ d y ↔ c x ≤ c y
      rcases a with ⟨a,b⟩|⟨a,b⟩
      · exact b.le_iff_le.trans a.le_iff_le.symm
      exact b.le_iff_ge.trans a.le_iff_ge.symm }
  obtain ⟨l',ll',hl⟩ := exists_between (lt_min lu ls)
  obtain ⟨r',hr,r'r⟩ := exists_between (max_lt vr tr)
  obtain ⟨f,hf,hg⟩ := extend_open e uv st (lt_min_iff.mp hl).1 (max_lt_iff.mp hr).1
    (lt_min_iff.mp hl).2 (max_lt_iff.mp hr).2
  refine ⟨f,supported_mono hf (Icc_subset_Ioo ll' r'r),?_⟩
  intro x
  refine (hg (i x)).trans ?_
  change (j (i.symm (i x))).val = _
  rw [i.symm_apply_apply]
  rfl

theorem interval_mono (a b : ℝ) (h : a < b) : StrictMono (Chart.interval a b h) := by
  intro x y xy
  have h₁ : (orderIsoIooNegOneOne ℝ x : ℝ) < (orderIsoIooNegOneOne ℝ y : ℝ) :=
    (orderIsoIooNegOneOne ℝ).strictMono xy
  exact div_lt_div_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_left h₁ (sub_pos.mpr h)) _) (by norm_num)

theorem spare_mono (n : ℕ) : StrictMono (spare n) :=
  (interval_mono 0 1 (by norm_num)).comp (interval_mono _ _ _)

theorem band_mono : StrictMono (inner.comp small) :=
  ((interval_mono 0 1 (by norm_num)).comp (interval_mono _ _ _)).comp (interval_mono _ _ _)

theorem aligned_comp (a : Aligned c d) (e : Chart) : Aligned (e.comp c) (e.comp d) := by
  rcases a with ⟨h,k⟩|⟨h,k⟩ <;> rcases e.sign with m|m
  · exact Or.inl ⟨m.comp h,m.comp k⟩
  · exact Or.inr ⟨m.comp_strictMono h,m.comp_strictMono k⟩
  · exact Or.inr ⟨m.comp_strictAnti h,m.comp_strictAnti k⟩
  exact Or.inl ⟨m.comp h,m.comp k⟩

#print axioms stretch
end
end K2180.Windows
