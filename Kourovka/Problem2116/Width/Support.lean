import Width.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Choose

noncomputable section
namespace Width

/-- The permutation fixes the complement of the indicated set pointwise. -/
def SupportedOn (U : Set F) (p : H) : Prop := ∀ x ∉ U, p x = x

private theorem split_infinite {S : Set F} (hs : S.Infinite) :
    ∃ A B : Set F, A.Infinite ∧ B.Infinite ∧ A ⊆ S ∧ B ⊆ S ∧
      ∀ x, x ∈ A → x ∈ B → False := by
  let _ : Infinite S := hs.to_subtype
  let e : (Bool × ℕ) ≃ S := Classical.choice inferInstance
  let f (b : Bool) (n : ℕ) : F := e (b, n)
  have hi (b : Bool) : Function.Injective (f b) := by
    intro n m h
    exact congrArg Prod.snd (e.injective (Subtype.ext h))
  refine ⟨Set.range (f true), Set.range (f false), Set.infinite_range_of_injective (hi true),
    Set.infinite_range_of_injective (hi false), ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (e (true, n)).property
  · rintro _ ⟨n, rfl⟩
    exact (e (false, n)).property
  · rintro _ ⟨n, rfl⟩ ⟨m, h⟩
    have he : (false, m) = (true, n) := e.injective (Subtype.ext h)
    cases he

/-- Extend a partial bijection inside U, fixing everything outside U. -/
private theorem extend_inside {A D U : Set F} (ha : A ⊆ U) (hd : D ⊆ U)
    (ha' : (U \ A).Infinite) (hd' : (U \ D).Infinite) (e : A ≃ D) :
    ∃ r : H, SupportedOn U r ∧ ∀ x : A, r x = (e x : F) := by
  classical
  let _ : Infinite ↥(U \ A) := ha'.to_subtype
  let _ : Infinite ↥(U \ D) := hd'.to_subtype
  let f : ↥(U \ A) ≃ ↥(U \ D) := Classical.choice inferInstance
  let w : Equiv.Perm U := (Equiv.Set.sumDiffSubset ha).symm.trans
    ((Equiv.sumCongr e f).trans (Equiv.Set.sumDiffSubset hd))
  refine ⟨Equiv.Perm.subtypeCongr (p := fun x => x ∈ U) w (Equiv.refl _), ?_, ?_⟩
  · intro x hx
    rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx]
    rfl
  · intro x
    rw [Equiv.Perm.subtypeCongr.left_apply _ _ (ha x.property)]
    simp only [w, Equiv.trans_apply,
      Equiv.Set.sumDiffSubset_symm_apply_of_mem ha (x := ⟨x, ha x.property⟩) x.property]
    rfl

/-- If infinitely much of A lands in U, match a thin part of that restriction twice
inside U. The middle factor then fixes A pointwise. -/
private theorem local_factor {A U : Set F} (hA : A.Infinite) (ha : A ⊆ U)
    (hc : (U \ A).Infinite) (p : H) (hp : (A ∩ p ⁻¹' U).Infinite) :
    ∃ q v r : H, SupportedOn U q ∧ SupportedOn Aᶜ v ∧ SupportedOn U r ∧
      p = q * v * r⁻¹ := by
  classical
  obtain ⟨D, E, hD, hE, hd, he, hde⟩ := split_infinite hp
  have hdU : D ⊆ U := fun _ h => ha (hd h).1
  have hpd : p '' D ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hd hx).2
  have hd' : (U \ D).Infinite := by
    apply hc.mono
    exact fun _ h => ⟨h.1, fun h' => h.2 (hd h').1⟩
  have hpd' : (U \ p '' D).Infinite := by
    apply ((Set.infinite_image_iff p.injective.injOn).2 hE).mono
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(he hx).2, ?_⟩
    rintro ⟨y, hy, hyx⟩
    exact hde x (p.injective hyx ▸ hy) hx
  let _ : Infinite A := hA.to_subtype
  let _ : Infinite D := hD.to_subtype
  let e : A ≃ D := Classical.choice inferInstance
  obtain ⟨r, hr, hr'⟩ := extend_inside ha hdU hc hd' e
  obtain ⟨q, hq, hq'⟩ := extend_inside ha hpd hc hpd' (e.trans (p.image D))
  refine ⟨q, q⁻¹ * (p * r), r, hq, ?_, hr, by group⟩
  intro x hx
  have h : x ∈ A := by simpa using hx
  have hqr : q x = p (r x) := by
    have hrx : r x = (e ⟨x, h⟩ : F) := hr' ⟨x, h⟩
    rw [hrx]
    exact hq' ⟨x, h⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hqr]
  exact q.symm_apply_apply x

/-- A fixed list of five supports works uniformly for all permutations.
The two possible outer supports are complements of disjoint infinite sets. -/
private theorem fixed_supports :
    ∃ U V W : Set F, U.Infinite ∧ Uᶜ.Infinite ∧ V.Infinite ∧ Vᶜ.Infinite ∧
      W.Infinite ∧ Wᶜ.Infinite ∧
      ∀ p : H, ∃ a b v r s : H, SupportedOn U a ∧ SupportedOn V b ∧
        SupportedOn W v ∧ SupportedOn U r ∧ SupportedOn V s ∧
        p = a * b * v * (r * s)⁻¹ := by
  obtain ⟨A, R, hA, hR, _, _, hAR⟩ := split_infinite (Set.infinite_univ (α := F))
  obtain ⟨B, C, hB, hC, hb, hc, hBC⟩ := split_infinite hR
  have haB : A ⊆ Bᶜ := fun x h h' => hAR x h (hb h')
  have haC : A ⊆ Cᶜ := fun x h h' => hAR x h (hc h')
  have hbA : (Bᶜ \ A).Infinite :=
    hC.mono fun x h => ⟨fun h' => hBC x h' h, fun h' => hAR x h' (hc h)⟩
  have hcA : (Cᶜ \ A).Infinite :=
    hB.mono fun x h => ⟨hBC x h, fun h' => hAR x h' (hb h)⟩
  have ha' : Aᶜ.Infinite := hR.mono fun x h h' => hAR x h' h
  refine ⟨Bᶜ, Cᶜ, Aᶜ, hA.mono haB, by simpa using hB, hA.mono haC, by simpa using hC,
    ha', by simpa using hA, ?_⟩
  intro p
  have hcover : A ⊆ (A ∩ p ⁻¹' Bᶜ) ∪ (A ∩ p ⁻¹' Cᶜ) := by
    intro x hx
    by_cases h : p x ∈ B
    · exact Or.inr ⟨hx, hBC (p x) h⟩
    · exact Or.inl ⟨hx, h⟩
  rcases Set.infinite_union.mp (hA.mono hcover) with h | h
  · obtain ⟨q, v, r, hq, hv, hr, hp⟩ := local_factor hA haB hbA p h
    exact ⟨q, 1, v, r, 1, hq, fun _ _ => rfl, hv, hr, fun _ _ => rfl, by simpa using hp⟩
  · obtain ⟨q, v, r, hq, hv, hr, hp⟩ := local_factor hA haC hcA p h
    exact ⟨1, q, v, 1, r, fun _ _ => rfl, hq, hv, fun _ _ => rfl, hr, by simpa using hp⟩

/-- Pass from bounds on a single fixed support to the full unrestricted product. -/
theorem bound_of_support {I : Type} (l : (I → H) → ℕ) (hl : IsLen l)
    (h : ∀ U : Set F, U.Infinite → Uᶜ.Infinite →
      ∃ L, ∀ a : I → H, (∀ i, SupportedOn U (a i)) → l a ≤ L) :
    ∃ L, ∀ a, l a ≤ L := by
  obtain ⟨U, V, W, hu, hu', hv, hv', hw, hw', hf⟩ := fixed_supports
  obtain ⟨L, hL⟩ := h U hu hu'
  obtain ⟨M, hM⟩ := h V hv hv'
  obtain ⟨N, hN⟩ := h W hw hw'
  refine ⟨L + M + N + (L + M), ?_⟩
  intro p
  choose a b v r s ha hb ht hr hs hp using fun i => hf (p i)
  have he : p = a * b * v * (r * s)⁻¹ := funext hp
  rw [he]
  refine (hl.mul _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (hl.mul _ _).trans (Nat.add_le_add
      ((hl.mul _ _).trans (Nat.add_le_add (hL a ha) (hM b hb))) (hN v ht))
  · rw [hl.inv]
    exact (hl.mul _ _).trans (Nat.add_le_add (hL r hr) (hM s hs))

end Width
