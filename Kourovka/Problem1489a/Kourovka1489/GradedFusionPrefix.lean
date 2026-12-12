import Kourovka1489.Tracked
import Kourovka1489.QuotientLaw

/-!
# Profiles and free doubles in lower central quotients

Taking a prefix preserves all the earlier quotients. Thus their abundance
parameters agree for arbitrary choices of profiles on the two groups.
-/

namespace Kourovka1489

open Finset

universe u

variable (G : Type u) [Group G] {p i t b : ℕ} {f fQ : ℕ → ℕ}

/-- The quotient obtained after truncating a second time. -/
noncomputable def prefixPrefixEquiv (hi : i ≤ t) :
    «prefix» («prefix» G t) i ≃* «prefix» G i :=
  (QuotientGroup.quotientMulEquivOfEq (JZSection.quotient_gamma (gamma G t) i).symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient (gamma G t) (gamma G i)
      (Subgroup.lowerCentralSeries_antitone _ hi))

variable [Finite G]

theorem profile_prefix_eq (hp : p.Prime) (hG : IsPGroup p G)
    (hf : Profile G p f) (hfQ : Profile («prefix» G t) p fQ)
    (hi : i ≤ t) : fQ i = f i := by
  let e := prefixPrefixEquiv G hi
  have h₁ := prefix_card G hp hG i
  have h₂ := prefix_card («prefix» G t) hp (hG.to_quotient (gamma G t)) i
  exact le_antisymm
    (abundance_of_surjective hp e.symm.toMonoidHom e.symm.surjective h₁ (hf i) h₂ (hfQ i))
    (abundance_of_surjective hp e.toMonoidHom e.surjective h₂ (hfQ i) h₁ (hf i))

/-- A double before the truncation is still a double of the same
abundance, including the final factor of the quotient. -/
theorem double_in_prefix (hp : p.Prime) (hG : IsPGroup p G)
    (hf : Profile G p f) (hfQ : Profile («prefix» G t) p fQ)
    (ht : t ≤ Group.nilpotencyClass G) (hi : i < t)
    (hd : i ∈ doublesAt G p f b) :
    i ∈ doublesAt («prefix» G t) p fQ b := by
  obtain ⟨hwide, ha, hb, hw⟩ := mem_filter.mp hd
  rw [doublesAt, prefix_wide G hp hG ht, mem_filter, wideBefore, mem_filter,
    profile_prefix_eq G hp hG hf hfQ hi.le,
    profile_prefix_eq G hp hG hf hfQ (show i+1 ≤ t from hi), prefix_width G hp hG hi]
  exact ⟨⟨mem_range.mpr hi, (mem_filter.mp hwide).2⟩, ha, hb, hw⟩

/-- Choose a profile on the quotient with its endpoint and all earlier
free doubles identified in the original group. -/
theorem exists_prefix_profile (hp : p.Prime) (hG : IsPGroup p G)
    (hf : Profile G p f) (ht : t ≤ Group.nilpotencyClass G) :
    ∃ fQ, Profile («prefix» G t) p fQ ∧
      fQ (Group.nilpotencyClass («prefix» G t)) = f t ∧
      (∀ i ≤ t, fQ i = f i) ∧
      (∀ i < t, ∀ b, i ∈ doublesAt G p f b → i ∈ doublesAt («prefix» G t) p fQ b) := by
  obtain ⟨fQ, hfQ⟩ := exists_profile («prefix» G t) hp (hG.to_quotient (gamma G t))
  refine ⟨fQ, hfQ, ?_, fun _ hi => profile_prefix_eq G hp hG hf hfQ hi,
    fun _ hi _ hd => double_in_prefix G hp hG hf hfQ ht hi hd⟩
  rw [prefix_class G hp hG ht]
  exact profile_prefix_eq G hp hG hf hfQ le_rfl

end Kourovka1489
