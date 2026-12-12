import Kourovka1489.RunCount
import Kourovka1489.InitialWidths
import Kourovka1489.DoubleCriterion

/-! # Fusion throughout an uninterrupted run of free doubles -/
namespace Kourovka1489
open scoped commutatorElement
open Finset
universe u
variable (G : Type u) [Group G] [Finite G] {p s t b a : ℕ} {f : ℕ → ℕ}

theorem run_fusion (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hst : s ≤ t) (hr : ∀ i, s ≤ i → i < t → i ∈ doublesAt G p f b)
    {x z : G} (hx : x ∉ gamma G s) (hz : z ∈ gamma G s) :
    IsConj (QuotientGroup.mk' (gamma G t) x) (QuotientGroup.mk' (gamma G t) (x*z)) := by
  induction t,hst using Nat.le_induction with
  | base =>
    have he : QuotientGroup.mk' (gamma G s) z = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    rw [map_mul, he, mul_one]
  | succ t hst ih =>
    have ht := ih (fun i hi hit => hr i hi (by omega))
    obtain ⟨w,hw⟩ := isConj_iff.mp ht
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (gamma G t) w
    let u := y*x*y⁻¹
    have he : QuotientGroup.mk' (gamma G t) u = QuotientGroup.mk' (gamma G t) (x*z) := by
      unfold u
      rwa [map_mul, map_mul, map_inv, ← map_mul]
    have hmem : u⁻¹ * (x*z) ∈ gamma G t := QuotientGroup.eq.mp he
    have hu : u ∉ gamma G t := by
      intro hu
      have h1 := (gamma G t).mul_mem hu hmem
      rw [mul_inv_cancel_left] at h1
      have h2 := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) hst h1
      exact hx (by simpa using (gamma G s).mul_mem h2 ((gamma G s).inv_mem hz))
    obtain ⟨h1,h2,h3⟩ := (mem_filter.mp (hr t hst (Nat.lt_succ_self t))).2
    have hn := free_double G hp hf (h2.trans h1.symm) h3
    let q := QuotientGroup.mk' (gamma G (t+1))
    have hc : IsConj (q u) (q u * q (u⁻¹*(x*z))) := prefix_fusion G hp hG hn
      (mt (mk_mem_layer_iff G t u).mp hu) ((mk_mem_layer_iff G t _).mpr hmem)
    rw [← map_mul, mul_inv_cancel_left] at hc
    exact (isConj_iff.mpr ⟨q y,by unfold u; rw [map_mul q (y*x),map_mul,map_inv]⟩).trans hc

/-- The conjugating elements can be distinguished in the first s layers,
where s is the length of the run. -/
theorem conjugation_bound {u s : ℕ} {x : G} (hx : x ∈ gamma G u)
    (hc : ∀ z ∈ gamma G (u+1),
      IsConj (QuotientGroup.mk' (gamma G (u+1+s)) x)
        (QuotientGroup.mk' (gamma G (u+1+s)) (x*z))) :
    Nat.card ((gamma G (u+1)).map (QuotientGroup.mk' (gamma G (u+1+s)))) ≤
      Nat.card («prefix» G s) := by
  let r := QuotientGroup.mk' (gamma G s)
  let q := QuotientGroup.mk' (gamma G (u+1+s))
  let Z := (gamma G (u+1)).map q
  have he (z : Z) : ∃ y : G, q y * q x * (q y)⁻¹ = q x * z.val := by
    obtain ⟨z',hz,he⟩ := z.property
    obtain ⟨w,hw⟩ := isConj_iff.mp (hc z' hz)
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (gamma G (u+1+s)) w
    refine ⟨y,?_⟩
    change q y = w at hy
    rw [hy, ← he, ← map_mul]
    exact hw
  choose y hy using he
  apply Nat.card_le_card_of_injective (fun z : Z => r (y z))
  intro z w heq
  let v := (y z)⁻¹ * y w
  have hv : v ∈ gamma G s := QuotientGroup.eq.mp heq
  have hvx : ⁅v,x⁆ ∈ gamma G (u+1+s) := by
    rw [show u+1+s = s+u+1 by omega]
    exact Power.gamma_comm G s u (Subgroup.commutator_mem_commutator hv hx)
  have hcomm : q v * q x = q x * q v := by
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr hvx
  have hw : q (y w) = q (y z)*q v := by rw [← map_mul]; unfold v; rw [mul_inv_cancel_left]
  apply Subtype.ext
  apply mul_left_cancel (a:=q x)
  rw [← hy z, ← hy w, hw]
  calc
    _ = q (y z) * (q v * q x) * (q v)⁻¹ * (q (y z))⁻¹ := by rw [hcomm]; group
    _ = _ := by group


theorem run_level (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    {u : ℕ} (hu : u < Group.nilpotencyClass G)
    (hr : ∀ i, u+1 ≤ i → i < u+1+s → i ∈ doublesAt G p f b) :
    2*s ≤ level G p s := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨x,hx,hn⟩ := Set.exists_of_ssubset (show (gamma G (u+1) : Set G) ⊂ (gamma G u : Set G)
      from gamma_lt G hu)
  have hl := conjugation_bound G (s:=s) hx (fun _ hz => run_fusion G hp hG hf (by omega) hr hn hz)
  have hlev : level G p (u+1+s) = level G p (u+1) + 2*s := by
    clear hl
    induction s with
    | zero => simp
    | succ s ih =>
      have h := ih (fun i hi hi' => hr i hi (by omega))
      rw [show u+1+s.succ = u+1+s+1 by omega, level_succ, h,
        (mem_filter.mp (hr (u+1+s) (by omega) (by omega))).2.2.2]
      omega
  rw [JZSection.quotient_gamma, RunCount.prefix_gamma_card G hp hG (show u+1 ≤ u+1+s by omega),
    hlev, prefix_card G hp hG, Nat.pow_le_pow_iff_right hp.one_lt] at hl
  omega

/-- No run of 6a+16 consecutive free doubles can start after the first factor. -/
theorem no_consecutive_run (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a) (hlarge : 14*a+33 < p)
    (ht : 1 ≤ t) (hr : ∀ i, t ≤ i → i < t+(6*a+16) → i ∈ doublesAt G p f b) : False := by
  let L := 6*a+16
  have hj : t+L-1 ∈ doublesAt G p f b := hr _ (by unfold L; omega) (by unfold L; omega)
  have hc := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
  have hc' : L ≤ Group.nilpotencyClass G := by omega
  have hk := initial_count G hp hG hf hend hc' (by unfold L; omega)
  obtain ⟨h0,h₂⟩ := initial_widths G hp hG hc' (by unfold L; omega) hk
  apply RunCount.impossible G hp hG hf hend (L:=L) rfl (by unfold L; omega) hc' _ h0 h₂
  intro s hs hs'
  apply run_level G hp hG hf (b:=b) (u:=t+L-s-1) (by omega)
  intro i hi hi'
  apply hr i (by omega)
  change i < t+L
  omega

end Kourovka1489
