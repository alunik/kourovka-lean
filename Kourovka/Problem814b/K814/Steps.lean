import K814.Forth
import K814.Input

/-! # Moving a missing level and realizing each of the other levels -/

namespace K814

variable {G : Type} [Group G]

private theorem sameAut (e : G ≃* G) (x y : G) : Same (e x) (e y) ↔ Same x y :=
  and_congr (R_map e x y) (R_map e y x)

private theorem samePull (e : G ≃* G) (x y : G) : Same (e x) y ↔ Same x (e.symm y) := by
  simpa only [MulEquiv.apply_symm_apply] using sameAut e x (e.symm y)

private theorem sameThrough (l : Laws G) {x y z : G} (hxy : Same x y) (hxz : Same x z) :
    Same y z :=
  ⟨l.trans hxy.2 hxz.1, l.trans hxz.2 hxy.1⟩

private def restricted (A : Subgroup G) (ha : A.FG) (e : G ≃* G) : Part G where
  D := A
  fg := ha
  f := e.toMonoidHom.comp A.subtype
  inj := fun _ _ h => Subtype.ext (e.injective h)

private theorem restrictedGood {A : Subgroup G} {ha : A.FG} {e : G ≃* G} {z : G}
    (h : ∀ x : A, ¬ Same (e x.val) z) : (restricted A ha e).Good R z := by
  refine ⟨fun x y => R_map e x.val y.val, ?_⟩
  rintro ⟨x, hx⟩
  exact h x hx

private theorem missedPullback {q : Part G} {z : G} (hq : q.Good R z)
    {e : G ≃* G} (he : ∀ a : q.D, e a.val = q.f a) : Miss q.D (e.symm z) := by
  intro a ha
  have hh := (samePull e a.val z).mpr ha
  rw [he a] at hh
  exact hq.2 ⟨a, hh⟩

private theorem fgAdded (q : Part G) (x : G) :
    (q.D ⊔ Subgroup.closure ({x} : Set G)).FG :=
  q.fg.sup ((Subgroup.fg_iff _).mpr ⟨{x}, rfl, Set.finite_singleton x⟩)

private theorem addedMem (q : Part G) (x : G) :
    x ∈ q.D ⊔ Subgroup.closure ({x} : Set G) :=
  Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton x))

/-- Move the forbidden preimage to a fresh level of the enlarged domain
before restricting the automorphism. -/
private theorem extendDomain (h : Basic G) (m : Move G) (z : G)
    (q : Part G) (hq : q.Good R z) (x : G) :
    ∃ q' : Part G, q'.Good R z ∧ q.Sub q' ∧ x ∈ q'.D := by
  obtain ⟨e, he⟩ := h.hom q hq.1
  have hv := missedPullback hq he
  let B := q.D ⊔ Subgroup.closure ({x} : Set G)
  obtain ⟨u, hBu, hAu, gap⟩ := h.avoid q.D B q.fg (fgAdded q x) _ hv
  obtain ⟨d, hfix, hd⟩ := m q.D q.fg u _ hAu hv gap
  refine ⟨restricted B (fgAdded q x) (d.trans e), restrictedGood ?_, ?_, addedMem q x⟩
  · intro b hb
    have hdz := (samePull e (d b.val) z).mp hb
    have hdb : Same (d b.val) (d u) :=
      ⟨h.laws.trans hdz.1 hd.2, h.laws.trans hd.1 hdz.2⟩
    exact hBu b ((sameAut d b.val u).mp hdb)
  · intro a
    refine ⟨⟨a.val, Subgroup.mem_sup_left a.property⟩, rfl, ?_⟩
    change e (d a.val) = q.f a
    rw [hfix a, he a]

/-- Adding a representative of the desired level must introduce no other
new levels. This is precisely where the insertion hypothesis is used. -/
private theorem extendLevels (h : Basic G) (ins : InsertLevel G) (z : G)
    (q : Part G) (hq : q.Good R z) (t : G) (ht : ¬ (R t z ∧ R z t)) :
    ∃ q' : Part G, q'.Good R z ∧ q.Sub q' ∧ q'.Hits R t := by
  obtain ⟨e, he⟩ := h.hom q hq.1
  have hv := missedPullback hq he
  by_cases hu : Miss q.D (e.symm t)
  · obtain ⟨c, hc, levels⟩ := ins q.D q.fg _ hu
    let B := q.D ⊔ Subgroup.closure ({c} : Set G)
    refine ⟨restricted B (fgAdded q c) e, restrictedGood ?_, ?_, ?_⟩
    · intro b hb
      have hbz := (samePull e b.val z).mp hb
      rcases levels b.val b.property with hbt | ⟨a, ha⟩
      · exact ht ((sameAut e.symm t z).mp (sameThrough h.laws hbt hbz))
      · exact hv a (sameThrough h.laws ha hbz)
    · intro a
      exact ⟨⟨a.val, Subgroup.mem_sup_left a.property⟩, rfl, he a⟩
    · exact ⟨⟨c, addedMem q c⟩, (samePull e c t).mpr hc⟩
  · unfold Miss at hu
    push Not at hu
    obtain ⟨a, ha⟩ := hu
    have hh := (samePull e a.val t).mpr ha
    rw [he a] at hh
    exact ⟨q, hq, fun b => ⟨b, rfl, rfl⟩, a, hh⟩

theorem omit_of_steps [Countable G] (h : Basic G) (m : Move G) (ins : InsertLevel G) :
    Omit G := by
  intro a b hab hba
  let A := Subgroup.closure ({a, b} : Set G)
  have fg : A.FG :=
    (Subgroup.fg_iff A).mpr ⟨{a, b}, rfl, (Set.finite_singleton b).insert a⟩
  have ha : a ∈ A := Subgroup.subset_closure (by simp)
  have hb : b ∈ A := Subgroup.subset_closure (by simp)
  obtain ⟨z, haz, _, _, hbz, miss⟩ := h.between A fg a b hab hba
  let p := restricted A fg (MulEquiv.refl G)
  have hp : p.Good R z := restrictedGood (fun x => miss x)
  obtain ⟨f, inj, agree, _, skip, hit⟩ :=
    go R z p hp (extendDomain h m z) (extendLevels h ins z)
  have fa : f a = a := agree ⟨a, ha⟩
  have fb : f b = b := agree ⟨b, hb⟩
  refine ⟨f, z, inj, fa.symm ▸ haz, skip, ?_⟩
  intro t ht
  rw [fb] at ht
  obtain ⟨x, hxt, htx⟩ := hit t (fun hs => hbz (h.laws.trans ht hs.1))
  exact ⟨x, htx, hxt⟩

end K814
