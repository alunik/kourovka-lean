import K2179.DyadicPL
import K2179.Barriers

/-!
# Extending dyadic charts with prescribed values

The prescribed map need only be given as a function with a finite dyadic
subdivision on the closed source interval. The two margins in the working
window can be arbitrarily small and its ends need not be dyadic.
-/

namespace K2179.DyadicPL

open K2179.Charts K2179.Split
open Set

noncomputable section

variable {a b c d l r u v : ℝ} {f g : ℝ → ℝ} {j k q : Line}

theorem Global.splice (hj : Global j) (hk : Global k) (hc : c ∈ dyad) (he : j c = k c) :
    ∃ q : Line, Global q ∧ (∀ x, x ≤ c → q x = j x) ∧ (∀ x, c ≤ x → q x = k x) := by
  obtain ⟨q,hl,hr⟩ := Barriers.splice he
  refine ⟨q, ?_, hl, hr⟩
  intro a b
  have left {x y : ℝ} (hy : y ≤ c) : PL q x y :=
    (hj x y).congr fun _ hz => (hl _ (hz.2.trans hy)).symm
  have right {x y : ℝ} (hx : c ≤ x) : PL q x y :=
    (hk x y).congr fun _ hz => (hr _ (hx.trans hz.1)).symm
  rcases le_total b c with hb|hb
  · exact left hb
  rcases le_total c a with ha|ha
  · exact right ha
  exact .glue ha hb hc (left le_rfl) (right le_rfl)

/-- The recursive definition of a finite subdivision alone ensures that the
prescribed map is the restriction of an increasing line homeomorphism. -/
theorem PL.realize (h : PL f a b) : ∃ j : Line, Global j ∧ EqOn j f (Icc a b) := by
  induction h with
  | affine i w hw eq =>
    let p (x : ℝ) := (2 : ℝ)^i * x + w
    have mono : StrictMono p :=
      fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h (by positivity)) _
    have onto : Function.Surjective p := by
      intro y
      exact ⟨(y-w) / (2 : ℝ)^i, by
        unfold p
        rw [mul_div_cancel₀ _ (by positivity)]
        ring⟩
    refine ⟨StrictMono.orderIsoOfSurjective p mono onto, fun _ _ => ?_, fun x hx => (eq x hx).symm⟩
    exact .affine i w hw fun _ _ => rfl
  | @glue a c b hac hcb hc l r ih₁ ih₂ =>
    obtain ⟨j,hj,ej⟩ := ih₁
    obtain ⟨k,hk,ek⟩ := ih₂
    have he : j c = k c := (ej ⟨hac,le_rfl⟩).trans (ek ⟨le_rfl,hcb⟩).symm
    obtain ⟨q,hq,hl,hr⟩ := hj.splice hk hc he
    refine ⟨q,hq,?_⟩
    intro x hx
    rcases le_total x c with h|h
    · exact (hl x h).trans (ej ⟨hx.1,h⟩)
    · exact (hr x h).trans (ek ⟨h,hx.2⟩)

theorem PL.strictMonoOn (h : PL f a b) : StrictMonoOn f (Icc a b) := by
  obtain ⟨j,_,he⟩ := h.realize
  intro x hx y hy lt
  rw [← he hx, ← he hy]
  exact j.strictMono lt

theorem PL.fragment (h : PL f a b) (ha : a ∈ dyad) (hb : b ∈ dyad)
    (hab : a ≤ b) (hl : f a = a) (hr : f b = b) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo a b) k ∧ EqOn k f (Icc a b) := by
  obtain ⟨j,_,he⟩ := h.realize
  have h₁ : j a = a := (he ⟨le_rfl,hab⟩).trans hl
  have h₂ : j b = b := (he ⟨hab,le_rfl⟩).trans hr
  obtain ⟨k,hk,out⟩ := Barriers.fragment (t := ⟨a,b,hab⟩) h₁ h₂
  have eq : EqOn k f (Icc a b) := fun x hx => (hk x hx).trans (he hx)
  have supp : Localized.Supported (Ioo a b) k := by
    intro x hx
    by_cases h' : x ∈ Icc a b
    · rw [eq h']
      rcases h'.1.eq_or_lt with rfl|e
      · exact hl
      rcases h'.2.eq_or_lt with rfl|e'
      · exact hr
      exact (hx ⟨e,e'⟩).elim
    · exact out x h'
  refine ⟨k, ?_, supp, eq⟩
  exact (h.congr eq.symm).extend_fixed hab ha hb
    (fun x hx => supp x fun hx' => hx.not_gt hx'.1)
    (fun x hx => supp x fun hx' => hx.not_gt hx'.2)

theorem PL.extend_dyadic_window (h : PL f a b) (ha : a ∈ dyad) (hb : b ∈ dyad)
    (hl : l ∈ dyad) (hr : r ∈ dyad) (hab : a ≤ b)
    (la : l < a) (br : b < r) (lc : l < f a) (dr : f b < r) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo l r) k ∧ EqOn k f (Icc a b) := by
  have hc := (h.preserves ⟨le_rfl,hab⟩).mpr ha
  have hd := (h.preserves ⟨hab,le_rfl⟩).mpr hb
  obtain ⟨p,hp,pl,pa⟩ := interpolate hl ha hl hc la lc
  obtain ⟨q,hq,qb,qr⟩ := interpolate hb hr hd hr br dr
  obtain ⟨j,hj,ej⟩ := h.realize
  obtain ⟨t,ht,tl,tr⟩ := (twoPieces hp).splice hj ha (pa.trans (ej ⟨le_rfl,hab⟩).symm)
  obtain ⟨s,hs,sl,sr⟩ := ht.splice (twoPieces hq) hb
    ((tr _ hab).trans ((ej ⟨hab,le_rfl⟩).trans qb.symm))
  have el : s l = l := (sl _ (la.le.trans hab)).trans ((tl _ la.le).trans pl)
  have er : s r = r := (sr _ br.le).trans qr
  obtain ⟨k,hk,supp,ek⟩ := (hs l r).fragment hl hr (la.le.trans (hab.trans br.le)) el er
  refine ⟨k,hk,supp,?_⟩
  intro x hx
  exact (ek ⟨la.le.trans hx.1,hx.2.trans br.le⟩).trans
    ((sl _ hx.2).trans ((tr _ hx.1).trans (ej hx)))

theorem small_dyadic {ε : ℝ} (he : 0 < ε) : ∃ δ ∈ dyad, 0 < δ ∧ δ < ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨(2 : ℝ)⁻¹ ^ n, ?_, by positivity, hn⟩
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  exact two_pow _

/-- The larger interval has room on both sides of the source and target.
The exterior ends are arbitrary real numbers. -/
theorem PL.supported_extension (h : PL f a b) (ha : a ∈ dyad) (hb : b ∈ dyad)
    (hab : a ≤ b) (la : l < a) (br : b < r) (lc : l < f a) (dr : f b < r) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo l r) k ∧ EqOn k f (Icc a b) := by
  have hc := (h.preserves ⟨le_rfl,hab⟩).mpr ha
  have hd := (h.preserves ⟨hab,le_rfl⟩).mpr hb
  have hm : min a (f a) ∈ dyad := by
    rcases min_choice a (f a) with e|e <;> rw [e] <;> assumption
  have hn : max b (f b) ∈ dyad := by
    rcases max_choice b (f b) with e|e <;> rw [e] <;> assumption
  obtain ⟨δ,hδ,pδ,sδ⟩ := small_dyadic (sub_pos.mpr (lt_min la lc))
  obtain ⟨ε,hε,pε,sε⟩ := small_dyadic (sub_pos.mpr (max_lt br dr))
  obtain ⟨k,hk,supp,eq⟩ := h.extend_dyadic_window ha hb (dyad.sub_mem hm hδ)
    (dyad.add_mem hn hε) hab (by linarith [min_le_left a (f a)])
    (by linarith [le_max_left b (f b)]) (by linarith [min_le_right a (f a)])
    (by linarith [le_max_right b (f b)])
  exact ⟨k,hk,fun x hx => supp x fun h' => hx ⟨by linarith [h'.1],by linarith [h'.2]⟩,eq⟩

/-- A chart is prescribed on a closed interval by its endpoint values
and dyadic subdivision. Only its restriction to that interval matters. -/
structure Chart (j : Line) (a b c d : ℝ) : Prop where
  pl : PL j a b
  left : j a = c
  right : j b = d

theorem chart_exists (ha : a ∈ dyad) (hb : b ∈ dyad) (hc : c ∈ dyad) (hd : d ∈ dyad)
    (hab : a < b) (hcd : c < d) : ∃ j : Line, Global j ∧ Chart j a b c d := by
  obtain ⟨j,hj,e₁,e₂⟩ := interpolate ha hb hc hd hab hcd
  exact ⟨j,twoPieces hj,twoPieces hj a b,e₁,e₂⟩

theorem Chart.symm (h : Chart j a b c d) : Chart j.symm c d a b := by
  rw [← h.left, ← h.right]
  exact ⟨h.pl.inverse,j.symm_apply_apply _,j.symm_apply_apply _⟩

theorem Chart.comp (h₂ : Chart k c d u v) (h₁ : Chart j a b c d) :
    Chart (k * j) a b u v := by
  refine ⟨?_, (congrArg k h₁.left).trans h₂.left, (congrArg k h₁.right).trans h₂.right⟩
  have h' : PL k (j a) (j b) := by rw [h₁.left, h₁.right]; exact h₂.pl
  exact h'.comp h₁.pl

theorem Chart.id (a b : ℝ) : Chart (1 : Line) a b a b :=
  ⟨.fixed fun _ _ => rfl,rfl,rfl⟩

theorem Chart.maps (h : Chart j a b c d) : MapsTo j (Icc a b) (Icc c d) := by
  intro x hx
  rw [← h.left, ← h.right]
  exact ⟨j.monotone hx.1,j.monotone hx.2⟩

theorem Chart.mem (h : Chart j a b c d) (x : ℝ) : j x ∈ Icc c d ↔ x ∈ Icc a b := by
  refine ⟨fun hx => ?_,fun hx => h.maps hx⟩
  simpa only [j.symm_apply_apply] using h.symm.maps hx

theorem Chart.image (h : Chart j a b c d) : j '' (Icc a b) = Icc c d := by
  refine Set.Subset.antisymm h.maps.image_subset ?_
  intro x hx
  exact ⟨j.symm x,h.symm.maps hx,j.apply_symm_apply x⟩

def Chart.iso (h : Chart j a b c d) : Icc a b ≃o Icc c d where
  toFun x := ⟨j x, h.maps x.property⟩
  invFun x := ⟨j.symm x, h.symm.maps x.property⟩
  left_inv x := Subtype.ext (j.symm_apply_apply x)
  right_inv x := Subtype.ext (j.apply_symm_apply x)
  map_rel_iff' := j.le_iff_le

@[simp] theorem Chart.iso_apply (h : Chart j a b c d) (x : Icc a b) :
    (h.iso x : ℝ) = j x := rfl

@[simp] theorem Chart.iso_symm (h : Chart j a b c d) : h.symm.iso = h.iso.symm := rfl

theorem Chart.iso_comp (h₂ : Chart k c d u v) (h₁ : Chart j a b c d) :
    (h₂.comp h₁).iso = h₁.iso.trans h₂.iso := rfl

theorem Chart.congr (h : Chart j a b c d) (hab : a ≤ b) (he : EqOn k j (Icc a b)) :
    Chart k a b c d :=
  ⟨h.pl.congr he.symm,(he ⟨le_rfl,hab⟩).trans h.left,(he ⟨hab,le_rfl⟩).trans h.right⟩

theorem Chart.eqOn_symm (h : Chart j a b c d) (he : EqOn k j (Icc a b)) :
    EqOn k.symm j.symm (Icc c d) := by
  intro x hx
  apply k.injective
  rw [k.apply_symm_apply,he (h.symm.maps hx),j.apply_symm_apply]

theorem Chart.supported_extension (h : Chart j a b c d)
    (ha : a ∈ dyad) (hb : b ∈ dyad) (hab : a ≤ b)
    (la : l < a) (br : b < r) (lc : l < c) (dr : d < r) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo l r) k ∧ Chart k a b c d ∧
      EqOn k j (Icc a b) ∧ EqOn k.symm j.symm (Icc c d) := by
  obtain ⟨k,hk,supp,he⟩ := h.pl.supported_extension ha hb hab la br
    (by rw [h.left]; exact lc) (by rw [h.right]; exact dr)
  exact ⟨k,hk,supp,h.congr hab he,he,h.eqOn_symm he⟩

theorem supported_chart (ha : a ∈ dyad) (hb : b ∈ dyad) (hc : c ∈ dyad) (hd : d ∈ dyad)
    (hab : a < b) (hcd : c < d) (la : l < a) (br : b < r) (lc : l < c) (dr : d < r) :
    ∃ k : Line, Global k ∧ Localized.Supported (Ioo l r) k ∧ Chart k a b c d := by
  obtain ⟨j,_,hj⟩ := chart_exists ha hb hc hd hab hcd
  obtain ⟨k,hk,hs,he,_⟩ := hj.supported_extension ha hb hab.le la br lc dr
  exact ⟨k,hk,hs,he⟩

/-- Exact conjugation depends only on the chart on the closed source interval.
There is no regularity requirement on the action being transported. -/
theorem conjugate_eq {s t : Line} (he : EqOn s t (Icc a b))
    (hk : Localized.Supported (Icc a b) k) :
    s * k * s⁻¹ = t * k * t⁻¹ := by
  apply OrderIso.ext
  funext x
  change s (k (s.symm x)) = t (k (t.symm x))
  by_cases hx : s.symm x ∈ Icc a b
  · have eq : t.symm x = s.symm x := by
      apply t.injective
      rw [t.apply_symm_apply,← he hx,s.apply_symm_apply]
    have hy : k (s.symm x) ∈ Icc a b := by
      by_contra h
      have h' : k (s.symm x) = s.symm x := k.injective (hk _ h)
      exact h (h'.symm ▸ hx)
    rw [eq,he hy]
  · have hy : t.symm x ∉ Icc a b := by
      intro h
      have eq : s.symm x = t.symm x := by
        apply s.injective
        rw [s.apply_symm_apply,he h,t.apply_symm_apply]
      exact hx (eq.symm ▸ h)
    rw [hk _ hx,hk _ hy,s.apply_symm_apply,t.apply_symm_apply]

/-- An exact coordinate change on a unit chart suffices to transport its
entire split action by conjugation. -/
theorem transport_onChart (q : Line) (he : ∀ t ∈ Icc (0 : ℝ) 1, q (j t) = k t)
    (p : orderPerm) : q * onChart j p * q⁻¹ = onChart k p := by
  have eq : EqOn q (k * j⁻¹ : Line) (Icc (j 0) (j 1)) := by
    intro x hx
    have hx' : j.symm x ∈ Icc (0 : ℝ) 1 :=
      ⟨j.le_symm_apply.mpr hx.1,j.symm_apply_le.mpr hx.2⟩
    change q x = k (j.symm x)
    simpa only [j.apply_symm_apply] using he _ hx'
  rw [conjugate_eq eq (fun x hx => onChart_out j p hx)]
  change k * j⁻¹ * (j * toLine p * j⁻¹) * (k * j⁻¹)⁻¹ = k * toLine p * k⁻¹
  group

/-- One supported dyadic PL map works for every binary action. -/
theorem Chart.transport (hj : Chart j 0 1 a b) (hk : Chart k 0 1 c d)
    (la : l < a) (br : b < r) (lc : l < c) (dr : d < r) :
    ∃ s : Line, Global s ∧ Localized.Supported (Ioo l r) s ∧
      (∀ t ∈ Icc (0 : ℝ) 1, s (j t) = k t) ∧
      ∀ p : orderPerm, s * onChart j p * s⁻¹ = onChart k p := by
  have ha : a ∈ dyad := by
    rw [← hj.left]
    exact (hj.pl.preserves ⟨le_rfl,zero_le_one⟩).mpr dyad.zero_mem
  have hb : b ∈ dyad := by
    rw [← hj.right]
    exact (hj.pl.preserves ⟨zero_le_one,le_rfl⟩).mpr dyad.one_mem
  have hab : a ≤ b := by
    rw [← hj.left,← hj.right]
    exact j.monotone zero_le_one
  obtain ⟨s,hs,supp,_,eq,_⟩ := (hk.comp hj.symm).supported_extension ha hb hab la br lc dr
  have h : ∀ t ∈ Icc (0 : ℝ) 1, s (j t) = k t := by
    intro t ht
    rw [eq (hj.maps ht)]
    change k (j.symm (j t)) = k t
    rw [j.symm_apply_apply]
  exact ⟨s,hs,supp,h,transport_onChart s h⟩

#print axioms PL.realize
#print axioms PL.supported_extension
#print axioms Chart.iso_comp
#print axioms Chart.iso_symm
#print axioms Chart.supported_extension
#print axioms supported_chart
#print axioms conjugate_eq
#print axioms Chart.transport

end

end K2179.DyadicPL
