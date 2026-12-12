import K2180.GenericTemplate

/-! Identify the correction and its later changes with the output of a
separated family of controllers. Only the level-one boxes enter a controller. -/
noncomputable section
namespace K2180.Generic.Fibers

open Set History
open scoped Classical
variable {I T : Type} {J : T → Type} {d : ℕ} (L : Fibers I d)
  (w : Word d) (a : Fin d) {S : Set I} (site : S → T) (H : I → ℤ)

def Over (t : T) : Set I := {i | i ∈ L.district w a site t ∧ H i = 1}

def Target (Y : T → Recursion.Chart) (c : ∀ t, J t → Recursion.Chart) : Prop :=
  ∀ t, range (fun j => (Y t).comp (c t j)) =
    range (fun i : L.Over w a site H t => L.box i.val)

variable {L w a site H} {Y : T → Recursion.Chart} {c : ∀ t, J t → Recursion.Chart}
  {M : T → Line}

namespace Target

variable (h : L.Target w a site H Y c)
include h

lemma off (hy : Recursion.Separated Y) (ho : ∀ t y, ¬ Recursion.Hit (c t) y → M t y = y)
    {z : ℝ} (hz : ∀ i ∈ L.region w a S, H i = 1 → ∀ y, L.box i y ≠ z) :
    Recursion.paste hy M z = z := by
  by_cases ht : Recursion.Hit Y z
  · obtain ⟨t,x,rfl⟩ := ht
    rw [Recursion.paste_on,ho]
    rintro ⟨j,y,rfl⟩
    obtain ⟨i,hi⟩ := (h t).le (mem_range_self j)
    have hg := (L.region_iff w a site i.val).mpr ⟨t,i.property.1⟩
    exact hz i.val hg i.property.2 y (congrArg (fun e : Recursion.Chart => e y) hi)
  exact Recursion.paste_off hy _ ht

theorem read (hy : Recursion.Separated Y) (hd : L.Distinct w a site)
    (hb : ∀ i, H i = 0 ∨ H i = 1) (q : T → Line)
    (hi : ∀ t j x, M t (c t j x) = c t j (q t x))
    (ho : ∀ t y, ¬ Recursion.Hit (c t) y → M t y = y) :
    Recursion.paste hy M = L.write (L.region w a S) (pow H (L.alongSite w a site q)) := by
  ext z
  by_cases hz : z ∈ (L.restricted (L.region w a S)).active
  · obtain ⟨i,y,rfl⟩ := mem_iUnion.mp hz
    change Recursion.paste hy M (L.box i.val y) =
      L.write (L.region w a S) _ (L.box i.val y)
    rw [write_on L _ _ i,pow]
    obtain ⟨t,ht⟩ := (L.region_iff w a site _).mp i.property
    rw [hd.at_site q ht]
    rcases hb i.val with he|he
    · rw [he,zpow_zero]
      apply h.off hy ho
      intro j _ hj x eq
      have e := L.sep eq
      rw [e,he] at hj
      contradiction
    · rw [he,zpow_one]
      let k : L.Over w a site H t := ⟨i.val,ht,he⟩
      obtain ⟨j,hj⟩ := (h t).ge (mem_range_self k)
      change (Y t).comp (c t j) = L.box i.val at hj
      rw [← hj, Recursion.Chart.comp_apply,Recursion.Chart.comp_apply,
        Recursion.paste_on,hi]
  · rw [L.write_off _ _ z hz]
    apply h.off hy ho
    intro i hi _ x eq
    exact hz (mem_iUnion.mpr ⟨⟨i,hi⟩,x,eq⟩)

theorem revise (hy : Recursion.Separated Y) (hd : L.Distinct w a site)
    (hb : ∀ i, H i = 0 ∨ H i = 1) (q q' : T → Line)
    (hi : ∀ t j x, M t (c t j x) = c t j ((q' t * (q t)⁻¹) x))
    (ho : ∀ t y, ¬ Recursion.Hit (c t) y → M t y = y) :
    Recursion.paste hy M = L.write (L.region w a S)
      (ratio H (L.alongSite w a site q) (L.alongSite w a site q')) := by
  rw [h.read hy hd hb (fun t => q' t * (q t)⁻¹) hi ho]
  apply congrArg (L.write (L.region w a S))
  funext i
  obtain ⟨t,ht⟩ := (L.region_iff w a site _).mp i.property
  rcases hb i.val with he|he <;> simp [ratio,pow,he,hd.at_site _ ht]

end Target
end K2180.Generic.Fibers
