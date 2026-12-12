import Kourovka1490.Assembly
import Kourovka1489.Solution
import Kourovka1489.GradedFusionFirst

/-!
# Reduction to one fixed interval of singleton factors

The finite interval may be chosen after the coclass bound and its starting
index are known. This avoids assuming that a simultaneous choice of a gap
size can be made uniformly in its starting index.
-/
namespace Kourovka1490
open Kourovka1489 Finset
universe u

/-- A finite interval of singleton layers after an exact center.
The final control on class numbers is for the quotient through the distant
wide factor d. All indices here start at zero. -/
def FixedGap : Prop :=
  ∀ a R b : ℕ, 1 ≤ b → ∃ L q : ℕ, ∀ p m : ℕ, p.Prime → q ≤ p →
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p^m →
    Nat.card (ConjClasses G) = Hall.count p m a →
    m ≤ Group.nilpotencyClass G + R →
    ∀ d, L ≤ d → b < d → d < Group.nilpotencyClass G → width G p d = 2 →
    Nat.card (ConjClasses («prefix» G (d+1))) ≤ (2*3^R+1+a+1)*p^3 →
    ExactCenter G b → (∀ i, b ≤ i → i < L → width G p i = 1) →
    width G p 0 = 2 ∧ ∀ i, 1 ≤ i → i < b → width G p i = 1

theorem locate_gap (R a b : ℕ) (L q : ℕ → ℕ) :
    ∃ bound : ℕ, ∀ (S : Finset ℕ), S.card ≤ R →
      ∃ t, b ≤ t ∧ t+2*a+2 ≤ bound ∧
        ∀ u, t ≤ u → u < t+2*a+2 →
          L u ≤ bound ∧ q u ≤ bound ∧ ∀ i, t ≤ i → i < L u → i ∉ S := by
  classical
  induction R generalizing b with
  | zero =>
    let M := ∑ i ∈ range (b+2*a+2), (L i + q i)
    refine ⟨b+2*a+2+M,?_⟩
    intro S hs
    have h : S = ∅ := card_eq_zero.mp (by omega)
    refine ⟨b,le_rfl,by omega,?_⟩
    intro u _ hu
    have hu' : L u + q u ≤ M :=
      single_le_sum (f := fun i => L i + q i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hu)
    exact ⟨by omega,by omega,by simp [h]⟩
  | succ R ih =>
    let M := ∑ i ∈ range (b+2*a+2), (L i + q i)
    let B := b+2*a+2+M
    obtain ⟨c,hc⟩ := ih B
    refine ⟨B+c,?_⟩
    intro S hs
    by_cases h : ∃ i ∈ S, i < B
    · obtain ⟨x,hx,hx'⟩ := h
      obtain ⟨t,ht,ht',h⟩ := hc (S.erase x)
        (by rw [card_erase_of_mem hx]; omega)
      refine ⟨t,by unfold B at ht; omega,by omega,?_⟩
      intro u hu hu'
      obtain ⟨h₁,h₂,h₃⟩ := h u hu hu'
      refine ⟨by omega,by omega,?_⟩
      intro i hi hi' hmem
      exact h₃ i hi hi' (mem_erase.mpr ⟨by omega,hmem⟩)
    · refine ⟨b,le_rfl,by unfold B; omega,?_⟩
      intro u _ hu
      have hu' : L u + q u ≤ M :=
        single_le_sum (f := fun i => L i + q i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hu)
      refine ⟨by unfold B; omega,by unfold B; omega,?_⟩
      intro i _ hi hmem
      exact h ⟨i,hmem,by unfold B; omega⟩

variable {G : Type u} [Group G] [Finite G] {p m R a d : ℕ}

theorem wide_card_le (hp : p.Prime) (hm : Nat.card G = p^m)
    (hR : m ≤ Group.nilpotencyClass G + R) : (wide G p).card ≤ R := by
  have he := coclass_sum G hp hm
  have h : (wide G p).card ≤ ∑ i ∈ range (Group.nilpotencyClass G), (width G p i - 1) := by
    calc
      _ = ∑ _i ∈ wide G p, 1 := by simp
      _ ≤ ∑ i ∈ wide G p, (width G p i - 1) := by
        refine sum_le_sum ?_
        intro i hi
        have := (mem_filter.mp hi).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  omega

theorem wide_quotient (hp : p.Prime) (hm : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hR : m ≤ Group.nilpotencyClass G + R)
    (hc : 2*R+6*a+4+4*kernelBudget R < p)
    (hpoly : 25*(6*a+8)^2 < p) (hp' : 2*3^R+1+a+1 < p)
    (hd : 1 ≤ d) (hdc : d < Group.nilpotencyClass G) (hw : 2 ≤ width G p d) :
    width G p d = 2 ∧ Nat.card (ConjClasses («prefix» G (d+1))) ≤ (2*3^R+1+a+1)*p^3 := by
  have hg := IsPGroup.of_card hm
  obtain ⟨f,hf⟩ := exists_profile G hp hg
  have he := profile_last G hp hm hf hk
  have hn : (wideBefore G p (d+1)).card ≤ R := by
    apply le_trans _ (wide_card_le hp hm hR)
    apply card_le_card
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans_le hdc),h₂⟩
  have hpos := tracked_positions G hp hg hf he hc hpoly hdc hw hn
  have hlev := tracked_level G hp hg hf he (t:=d+1) hdc
  have hL : level G p (d+1) ≤ (2*3^R+1)*p := by rw [add_mul,one_mul]; omega
  have hcount := tracked_count G hp hg hf he hdc hL
  have hlt : Nat.card (ConjClasses («prefix» G (d+1))) < p^4 := by
    rw [pow_succ' p 3]
    exact hcount.trans_lt (Nat.mul_lt_mul_of_pos_right hp' (pow_pos hp.pos _))
  exact ⟨le_antisymm (width_add_one_le_three G hp hg hd hdc hlt) hw,hcount⟩

theorem initial_of_fixed_gap (H : FixedGap.{u}) : InitialWidths.{u} := by
  classical
  intro a k
  obtain ⟨R,hR⟩ := uniform_coclass.{u} a
  choose L q h using fun b => H a R (b+1) (by omega)
  let L' := fun i => L (i-1)
  let q' := fun i => q (i-1)
  obtain ⟨B,hB⟩ := locate_gap R a (k+1) L' q'
  refine ⟨B+1, B+(2*R+6*a+4+4*kernelBudget R)+25*(6*a+8)^2+(2*3^R+1+a+1)+1, ?_⟩
  intro p m hp hl G _ _ hm hk d hdb hdc hw
  have hg := IsPGroup.of_card hm
  have hr : m ≤ Group.nilpotencyClass G + R := by
    have hme : 2*(m/2) + m%2 = m := by omega
    have ht := hR p (m/2) (m%2) hp (by omega) G (by rwa [hme]) hk
    omega
  have hsmall := wide_card_le hp hm hr
  obtain ⟨hd,hc⟩ := wide_quotient hp hm hk hr (by omega) (by omega) (by omega)
    (by omega) hdc hw
  obtain ⟨t,ht,ht',hT⟩ := hB (wide G p) hsmall
  obtain ⟨f,hf⟩ := exists_profile G hp hg
  obtain ⟨b,hb,hb',hz⟩ := exact_near hp hg hf a t
    (profile_last G hp hm hf hk) (by omega)
  obtain ⟨hL,hq,hs⟩ := hT b hb hb'
  have hb1 : b-1+1 = b := by omega
  have H' := h (b-1)
  rw [hb1] at H'
  have hlines : ∀ i, b ≤ i → i < L (b-1) → width G p i = 1 := by
    intro i hi hi'
    change L (b-1) ≤ B at hL
    have hic : i < Group.nilpotencyClass G := by omega
    have hpw := width_pos G hp hg hic
    have hn : ¬ 2 ≤ width G p i :=
      fun h₂ => hs i (by omega) hi' (mem_filter.mpr ⟨mem_range.mpr hic,h₂⟩)
    omega
  obtain ⟨hzero,hrest⟩ := H' p m hp (hq.trans (by omega)) G hm hk hr d
    (hL.trans (by omega)) (by omega) hdc hd hc hz hlines
  exact ⟨hzero,fun i hi hi' => hrest i hi (by omega)⟩

theorem uniform_of_fixed_gap_and_power (h : FixedGap.{u}) (op : PowerObstruction.{u}) :
    UniformCoincidence.{u} :=
  uniform_of_initial_and_power (initial_of_fixed_gap h) op

#print axioms uniform_of_fixed_gap_and_power
end Kourovka1490
