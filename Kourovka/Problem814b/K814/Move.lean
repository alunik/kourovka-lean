import K814.Input
import K814.Closed

namespace K814

/-- Every level missed by a finitely generated subgroup has a representative
centralizing that subgroup. -/
def CentralAt (G : Type) [Group G] : Prop :=
  ∀ A : Subgroup G, A.FG → ∀ t : G, Miss A t →
    ∃ c : G, Same c t ∧ ∀ a : A, Commute c a.val

variable {G : Type} [Group G]

theorem same_zpow (x : G) (n : ℤ) (hn : n ≠ 0) : Same (x ^ n) x := by
  constructor
  · refine ⟨1, Nat.zero_lt_one, ?_⟩
    rw [pow_one]
    exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton x)) n
  · cases n with
    | ofNat m =>
      have hm : m ≠ 0 := fun e => hn (by simp [e])
      refine ⟨m, Nat.pos_of_ne_zero hm, ?_⟩
      simp only [Int.ofNat_eq_natCast, zpow_natCast]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    | negSucc m =>
      refine ⟨m+1, Nat.succ_pos _, ?_⟩
      rw [zpow_negSucc]
      exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_normalClosure (Set.mem_singleton _))

private theorem sameTrans (l : Laws G) {x y z : G}
    (a : Same x y) (b : Same y z) : Same x z :=
  ⟨l.trans a.1 b.1, l.trans b.2 a.2⟩

private theorem compareSame (l : Laws G) {x y a b : G}
    (hx : Same x a) (hy : Same y b) : R x y ↔ R a b :=
  ⟨fun h => l.trans hx.2 (l.trans h hy.1), fun h => l.trans hx.1 (l.trans h hy.2)⟩

private theorem largerFactor (l : Laws G) {x y : G} (h : R y x) (hne : ¬ R x y) :
    Same (x * y) x := by
  refine ⟨l.mul (l.refl x) h, ?_⟩
  rcases l.total y (x * y) with h' | h'
  · simpa using l.mul (l.refl (x * y)) (l.trans (l.inv y) h')
  · exact (hne (by simpa using l.mul h' (l.inv y))).elim

private def adjoin (A : Subgroup G) (c : G) (hc : ∀ a : A, Commute c a.val) :
    (A × Multiplicative ℤ) →* G where
  toFun p := p.1.val * c ^ p.2.toAdd
  map_one' := by simp
  map_mul' p q := by
    change (p.1.val * q.1.val) * c ^ (p.2.toAdd + q.2.toAdd) =
      (p.1.val * c ^ p.2.toAdd) * (q.1.val * c ^ q.2.toAdd)
    rw [zpow_add, mul_assoc, ← mul_assoc q.1.val, ← ((hc q.1).zpow_left _).eq]
    simp only [mul_assoc]

private theorem adjoin_range (A : Subgroup G) (c : G) (hc : ∀ a : A, Commute c a.val) :
    (adjoin A c hc).range = A ⊔ Subgroup.closure ({c} : Set G) := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    have ha : A ≤ A ⊔ Subgroup.closure ({c} : Set G) := le_sup_left
    have hb : Subgroup.closure ({c} : Set G) ≤ A ⊔ Subgroup.closure ({c} : Set G) :=
      le_sup_right
    exact Subgroup.mul_mem _ (ha p.1.property)
      (hb (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton c)) p.2.toAdd))
  · apply sup_le
    · intro x hx
      exact ⟨(⟨x,hx⟩, 1), by simp [adjoin]⟩
    · apply (Subgroup.closure_le _).mpr
      rintro x (rfl : x = c)
      exact ⟨(1, Multiplicative.ofAdd 1), by simp [adjoin]⟩

private theorem adjoin_inj (l : Laws G) {A : Subgroup G} {c t : G}
    (hc : ∀ a : A, Commute c a.val) (hct : Same c t) (hm : Miss A t) :
    Function.Injective (adjoin A c hc) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨a,n⟩ h
  change a.val * c ^ n.toAdd = 1 at h
  have hn : n.toAdd = 0 := by
    by_contra hn
    have he : c ^ n.toAdd = a.val⁻¹ := by
      simpa using congrArg (fun z => a.val⁻¹ * z) h
    have hmem : c ^ n.toAdd ∈ A := he.symm ▸ A.inv_mem a.property
    exact hm ⟨_, hmem⟩ (sameTrans l (same_zpow c n.toAdd hn) hct)
  refine Prod.ext (Subtype.ext ?_) (congrArg Multiplicative.ofAdd hn)
  simpa [hn] using h

private theorem adjoin_level (l : Laws G) {A : Subgroup G} {c t : G}
    (hc : ∀ a : A, Commute c a.val) (hct : Same c t) (hm : Miss A t)
    (p : A × Multiplicative ℤ) :
    ((p.2.toAdd = 0 ∨ R t p.1.val) ∧ Same (adjoin A c hc p) p.1.val) ∨
    (¬ (p.2.toAdd = 0 ∨ R t p.1.val) ∧ Same (adjoin A c hc p) t) := by
  by_cases hn : p.2.toAdd = 0
  · left
    refine ⟨Or.inl hn, ?_⟩
    change Same (p.1.val * c ^ p.2.toAdd) p.1.val
    rw [hn, zpow_zero, mul_one]
    exact ⟨l.refl _, l.refl _⟩
  have hs := sameTrans l (same_zpow c _ hn) hct
  by_cases hr : R t p.1.val
  · exact Or.inl ⟨Or.inr hr, largerFactor l (l.trans hs.1 hr)
      (fun h => hm p.1 ⟨l.trans h hs.1, hr⟩)⟩
  · refine Or.inr ⟨not_or.mpr ⟨hn, hr⟩, ?_⟩
    change Same (p.1.val * c ^ p.2.toAdd) t
    rw [← ((hc p.1).zpow_left _).eq]
    exact sameTrans l (largerFactor l (l.trans ((l.total _ _).resolve_left hr) hs.2)
      (fun h => hr (l.trans hs.2 h))) hs

private theorem adjoin_compare (l : Laws G) {A : Subgroup G} {c d u v : G}
    (hc : ∀ a : A, Commute c a.val) (hd : ∀ a : A, Commute d a.val)
    (hcu : Same c u) (hdv : Same d v) (hu : Miss A u) (hv : Miss A v)
    (gap : Gap A u v) (p q : A × Multiplicative ℤ) :
    R (adjoin A d hd p) (adjoin A d hd q) ↔ R (adjoin A c hc p) (adjoin A c hc q) := by
  have paired (r : A × Multiplicative ℤ) :
      (Same (adjoin A c hc r) r.1.val ∧ Same (adjoin A d hd r) r.1.val) ∨
      (Same (adjoin A c hc r) u ∧ Same (adjoin A d hd r) v) := by
    have he : (r.2.toAdd = 0 ∨ R u r.1.val) ↔ (r.2.toAdd = 0 ∨ R v r.1.val) :=
      or_congr Iff.rfl (gap r.1).2
    rcases adjoin_level l hc hcu hu r with ⟨h₁, a⟩ | ⟨h₁, a⟩ <;>
      rcases adjoin_level l hd hdv hv r with ⟨h₂, b⟩ | ⟨h₂, b⟩
    · exact Or.inl ⟨a, b⟩
    · exact (h₂ (he.mp h₁)).elim
    · exact (h₁ (he.mpr h₂)).elim
    · exact Or.inr ⟨a, b⟩
  rcases paired p with ⟨pc,pd⟩ | ⟨pc,pd⟩ <;>
    rcases paired q with ⟨qc,qd⟩ | ⟨qc,qd⟩ <;>
    rw [compareSame l pd qd, compareSame l pc qc]
  · exact (gap p.1).1.symm
  · exact (gap q.1).2.symm
  · exact iff_of_true (l.refl _) (l.refl _)

theorem insert_of_central (h : Basic G) (ht : LN G) (hc : CentralAt G) : InsertLevel G := by
  intro A hA t hm
  obtain ⟨c,hct,comm⟩ := hc A hA t hm
  refine ⟨c,hct,?_⟩
  intro y hy
  rw [← adjoin_range A c comm] at hy
  obtain ⟨p,rfl⟩ := hy
  rcases adjoin_level h.laws comm hct hm p with ⟨_,ha⟩ | ⟨_,ha⟩
  · exact Or.inr ⟨p.1,ha⟩
  · exact Or.inl ha

theorem move_of_central (h : Basic G) (ht : LN G) (hc : CentralAt G) : Move G := by
  intro A hA u v hu hv gap
  obtain ⟨c,hcu,commc⟩ := hc A hA u hu
  obtain ⟨d,hdv,commd⟩ := hc A hA v hv
  let F := adjoin A c commc
  let T := adjoin A d commd
  have hF : Function.Injective F := adjoin_inj h.laws commc hcu hu
  have hT : Function.Injective T := adjoin_inj h.laws commd hdv hv
  let E := MonoidHom.ofInjective hF
  have fg : F.range.FG := by
    rw [adjoin_range A c commc]
    exact hA.sup ((Subgroup.fg_iff _).mpr ⟨{c}, rfl, Set.finite_singleton c⟩)
  let p : Part G := ⟨F.range, fg, T.comp E.symm.toMonoidHom, hT.comp E.symm.injective⟩
  have respect (x y : p.D) : R (p.f x) (p.f y) ↔ R x.val y.val := by
    have hr := adjoin_compare h.laws commc commd hcu hdv hu hv gap (E.symm x) (E.symm y)
    change R (T (E.symm x)) (T (E.symm y)) ↔ R (F (E.symm x)) (F (E.symm y)) at hr
    rw [MonoidHom.apply_ofInjective_symm hF, MonoidHom.apply_ofInjective_symm hF] at hr
    exact hr
  obtain ⟨e,he⟩ := h.hom p respect
  have agree (x : A × Multiplicative ℤ) : e (F x) = T x := by
    have hx := he (E x)
    change e (F x) = T (E.symm (E x)) at hx
    rwa [E.symm_apply_apply] at hx
  refine ⟨e, ?_, ?_⟩
  · intro a
    simpa [F, T, adjoin] using agree (a, 1)
  · have hcd : e c = d := by
      simpa [F, T, adjoin] using agree (1, Multiplicative.ofAdd 1)
    have huc : Same (e u) (e c) :=
      ⟨(R_map e u c).mpr hcu.2, (R_map e c u).mpr hcu.1⟩
    rw [hcd] at huc
    exact sameTrans h.laws huc hdv

end K814
