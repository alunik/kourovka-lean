import Kourovka1489.Hall
import Kourovka1489.Excess
import Kourovka1489.Parity

/-! # An exact criterion for uniform coclass and parity of gaps -/
namespace Kourovka1489
open Finset
universe u

def UniformDoubles : Prop :=
  ∀ a : ℕ, ∃ B : ℕ, ∀ p : ℕ, p.Prime →
    ∀ (Q : Type u) [Group Q] [Finite Q], IsPGroup p Q →
      ∀ f : ℕ → ℕ, Profile Q p f → f (Group.nilpotencyClass Q) = a →
        ∀ b ≤ a, (doublesAt Q p f b).card ≤ B

variable (G : Type u) [Group G] [Finite G] {p m a b i j : ℕ} {f : ℕ → ℕ}

theorem uniform_of_doubles (hd : UniformDoubles.{u}) : UniformCoclass.{u} := by
  intro a
  obtain ⟨B,hB⟩ := hd a
  refine ⟨(a+1)*(B+1)+a,?_⟩
  intro p n e hp he Q _ _ hg hk
  have hQ := IsPGroup.of_card hg
  obtain ⟨f,hf⟩ := exists_profile Q hp hQ
  have hend := profile_last Q hp hg hf (a:=a) (by rw [Hall.count_eq he, hk])
  have hw := wide_le_of_doubles Q hp hQ hf hend (hB p hp Q hQ f hf hend)
  have h := coclass_le_wide_add_abundance Q hp hg hf hend
  omega

theorem doubles_of_uniform (hu : UniformCoclass.{u}) : UniformDoubles.{u} := by
  intro a
  obtain ⟨B, hB⟩ := hu a
  refine ⟨B,?_⟩
  intro p hp Q _ _ hQ f hf hend b _
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := hQ.exists_card_eq
  obtain ⟨a',ha⟩ := hall_law p hp Q m hm
  have eq := profile_last Q hp hm hf ha
  rw [← eq, hend] at ha
  have h := hB p (m/2) (m%2) hp (by omega) Q (by rwa [show 2*(m/2)+m%2=m by omega]) ha
  have hm' := coclass_sum Q hp hm
  have hle : (doublesAt Q p f b).card ≤
      ∑ i ∈ range (Group.nilpotencyClass Q), (width Q p i - 1) := by
    calc
      _ = ∑ _i ∈ doublesAt Q p f b, 1 := by simp
      _ ≤ ∑ i ∈ doublesAt Q p f b, (width Q p i - 1) := by
        exact sum_le_sum fun i hi => by rw [(mem_filter.mp hi).2.2.2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        ((filter_subset _ _).trans (filter_subset _ _)) (fun _ _ _ => Nat.zero_le _)
  omega

/-- The equivalence uses neither an external order bound nor a large-prime assumption. -/
theorem uniform_iff_doubles : UniformCoclass.{u} ↔ UniformDoubles.{u} :=
  ⟨doubles_of_uniform, uniform_of_doubles⟩

theorem even_at_double (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hi : i ∈ doublesAt G p f b) : level G p i % 2 = 0 := by
  obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hi).2
  have h4 := prefix_card G hp hG (i+1)
  have h5 := hf i
  have h6 := hf (i+1)
  rw [level_succ, h3] at h4 h6
  rw [h1] at h5
  rw [h2] at h6
  have h := Parity.prefix_free_double_even hp hG h3 h4 h5 h6
    (fun C _ _ _ hC => hall_law p hp _ _ hC)
  omega

/-- Indices are zero-based. Even level before and after each double forces
the number of singleton steps strictly between successive doubles to be even. -/
theorem consecutive_doubles_odd (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hi : i ∈ doublesAt G p f b) (hj : j ∈ doublesAt G p f b) (hij : i < j)
    (hn : ∀ k, i < k → k < j → k ∉ doublesAt G p f b) : (j-i) % 2 = 1 := by
  have hci := even_at_double G hp hG hf hi
  have hcj := even_at_double G hp hG hf hj
  have hj' := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
  have hsing : ∀ k, i < k → k < j → width G p k = 1 := by
    intro k hik hkj
    have hk := hkj.trans hj'
    have hw := width_pos G hp hG hk
    obtain ⟨h₁,h₂,h₃⟩ := double_interval G hp hG hf hi hj hik.le hkj.le
    by_contra! he
    exact hn k hik hkj (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hk,by omega⟩,h₁,h₂,by omega⟩)
  have lev : ∀ k, i+1 ≤ k → k ≤ j → level G p k + i = level G p i + k + 1 := by
    intro k h
    induction k, h using Nat.le_induction with
    | base =>
      intro _
      rw [level_succ, (mem_filter.mp hi).2.2.2]
      omega
    | succ k hik ih =>
      intro hk
      have h := ih (by omega)
      rw [level_succ, hsing k hik (by omega)]
      omega
  have := lev j hij le_rfl
  omega

end Kourovka1489
