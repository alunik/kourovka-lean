import Kourovka1489.Reduction
import Kourovka1489.Profile

/-! Reduction to the number of free double steps with a common abundance.
Every index in the interval between such steps has constant abundance. -/

namespace Kourovka1489
open Finset
universe u

variable (G : Type u) [Group G] [Finite G] {p : ℕ}

noncomputable def doublesAt (p : ℕ) (f : ℕ → ℕ) (b : ℕ) : Finset ℕ :=
  (wide G p).filter (fun i => f i = b ∧ f (i+1) = b ∧ width G p i = 2)

theorem double_interval (hp : p.Prime) (hG : IsPGroup p G) {f : ℕ → ℕ} (hf : Profile G p f)
    {b i j k : ℕ} (hi : i ∈ doublesAt G p f b) (hj : j ∈ doublesAt G p f b)
    (hik : i ≤ k) (hkj : k ≤ j) :
    f k = b ∧ f (k+1) = b ∧ width G p k ≤ 2 := by
  have hm := profile_mono G hp hG hf
  have hi' := (mem_filter.mp hi).2.1
  have hj' := (mem_filter.mp hj).2.2.1
  have h1 := hm hik
  have h2 : f k ≤ f (k+1) := hm (Nat.le_succ k)
  have h3 : f (k+1) ≤ f (j+1) := hm (Nat.succ_le_succ hkj)
  have eq : f (k+1) = f k := by omega
  exact ⟨by omega, by omega, width_le_two G hp hG hf eq⟩

theorem wide_le_of_doubles (hp : p.Prime) (hG : IsPGroup p G)
    {f : ℕ → ℕ} (hf : Profile G p f) {a B : ℕ} (hend : f (Group.nilpotencyClass G) = a)
    (hb : ∀ b ≤ a, (doublesAt G p f b).card ≤ B) :
    (wide G p).card ≤ (a+1)*(B+1) := by
  have hmono := profile_mono G hp hG hf
  have him : ∀ i ∈ wide G p, f i ∈ range (a+1) := by
    intro i hi
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have := hmono hi'.le
    rw [mem_range]
    omega
  by_contra! hbad
  have hlt : (range (a+1)).card * (B+1) < (wide G p).card := by simpa using hbad
  obtain ⟨b,hb',hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to him hlt
  let s := (wide G p).filter (fun i => f i = b)
  have hne : s.Nonempty := card_pos.mp (lt_trans (by omega : 0 < B+1) hcard)
  let j := s.max' hne
  have hj : f j = b := (mem_filter.mp (s.max'_mem hne)).2
  have sub : s.erase j ⊆ doublesAt G p f b := by
    intro i hi
    have ⟨hne',hi'⟩ := mem_erase.mp hi
    have ⟨hwi,hfi⟩ := mem_filter.mp hi'
    have hij : i < j := lt_of_le_of_ne (s.le_max' i hi') hne'
    have hlo : f i ≤ f (i+1) := hmono (Nat.le_succ i)
    have hhi := hmono (show i+1 ≤ j from hij)
    have he : f (i+1) = f i := by omega
    have hwidth : 2 ≤ width G p i := (mem_filter.mp hwi).2
    exact mem_filter.mpr ⟨hwi,hfi,he.trans hfi,le_antisymm (width_le_two G hp hG hf he) hwidth⟩
  have hsmall := (card_le_card sub).trans (hb b (Nat.le_of_lt_succ (mem_range.mp hb')))
  rw [card_erase_of_mem (s.max'_mem hne)] at hsmall
  change B + 1 < s.card at hcard
  omega

/-- Uniform bound to be supplied by the gap arguments, for a single constant
value of abundance along the lower central quotients. -/
def BoundedFreeDoubles : Prop :=
  ∀ a : ℕ, ∃ B p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
    ∀ (Q : Type u) [Group Q] [Finite Q], IsPGroup p Q →
    ∀ f : ℕ → ℕ, Profile Q p f → f (Group.nilpotencyClass Q) = a →
    ∀ b ≤ a, (doublesAt Q p f b).card ≤ B

theorem eventuallyFewWide_of_doubles (law : HallLaw.{u}) (hd : BoundedFreeDoubles.{u}) :
    EventuallyFewWide.{u} := by
  intro a
  obtain ⟨B,p₀,hB⟩ := hd a
  refine ⟨(a+1)*(B+1),p₀,?_⟩
  intro p n e hp hlo he Q _ _ hg hk
  have hQ := IsPGroup.of_card hg
  obtain ⟨f,hf⟩ := profile_exists Q law hp hQ
  have hend := profile_last Q hp hg hf (a:=a) (by rw [Hall.count_eq he, hk])
  exact wide_le_of_doubles Q hp hQ hf hend (hB p hp hlo Q hQ f hf hend)

/-- A conditional reduction. All three inputs must still be proved. -/
theorem uniform_of_free_doubles (law : HallLaw.{u}) (order : PolynomialOrder.{u})
    (hd : BoundedFreeDoubles.{u}) : UniformCoclass.{u} :=
  uniform_of_order_and_wide order (eventuallyFewWide_of_doubles law hd)

end Kourovka1489
