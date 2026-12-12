import K2148.SeparatorMetric
import Mathlib.Data.List.Sort

/-!
# Ordered lists of separating cosets

Iterate over possible entrance distances. Uniqueness at each distance
makes the resulting list canonical, with no ordering required on cosets.
-/

namespace K2148.Cay

variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {K : ℕ}
  {U : G ⧸ H} {a b : G}

private theorem Forced.prefix (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (a b : G) (n : ℕ) :
    ∃ l : List (G ⧸ H), (∀ U, U ∈ l ↔ X.Separator Y K a b U ∧ Y.dist a U < n) ∧
      l.Pairwise (fun U V => Y.dist a U < Y.dist a V) := by
  induction n with
  | zero => exact ⟨[], by simp, .nil⟩
  | succ n ih =>
    obtain ⟨l, hmem, ho⟩ := ih
    by_cases ex : ∃ U : G ⧸ H, X.Separator Y K a b U ∧ Y.dist a U = n
    · obtain ⟨U, hu, he⟩ := ex
      refine ⟨l ++ [U], ?_, List.pairwise_append.mpr ⟨ho, by simp, ?_⟩⟩
      · intro V
        rw [List.mem_append, List.mem_singleton, hmem]
        constructor
        · rintro (⟨hv, hlt⟩ | rfl)
          · exact ⟨hv, by omega⟩
          · exact ⟨hu, by omega⟩
        · rintro ⟨hv, hlt⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with lt | eq
          · exact .inl ⟨hv, lt⟩
          · exact .inr (hf.dist_injective hs hv hu (eq.trans he.symm))
      · intro V hv W hw
        obtain rfl := List.mem_singleton.mp hw
        exact ((hmem V).mp hv).2.trans_eq he.symm
    · refine ⟨l, ?_, ho⟩
      intro V
      rw [hmem]
      constructor
      · rintro ⟨hv, hd⟩
        exact ⟨hv, by omega⟩
      · rintro ⟨hv, hd⟩
        have hne : Y.dist a V ≠ n := fun he => ex ⟨V, hv, he⟩
        exact ⟨hv, by omega⟩

noncomputable def Forced.seps (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (a b : G) : List (G ⧸ H) := (hf.prefix hs a b (Y.d a b)).choose

theorem Forced.mem_seps (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) :
    U ∈ hf.seps hs a b ↔ X.Separator Y K a b U := by
  rw [seps, (hf.prefix hs a b (Y.d a b)).choose_spec.1]
  refine and_iff_left_of_imp ?_
  intro hu
  have hc := hf.cross hs hu
  unfold Cross at hc
  omega

theorem Forced.ordered_seps (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (a b : G) : Correction.OrderedSide Y.d Y.dist a b (hf.seps hs a b) where
  increasing := (hf.prefix hs a b (Y.d a b)).choose_spec.2
  through _ hu := hf.cross hs ((hf.mem_seps hs).mp hu)
  diameter := hs.diameter a b

private theorem Forced.seps_eq (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    {l : List (G ⧸ H)} (ho : l.Pairwise (fun U V => Y.dist a U < Y.dist a V))
    (hm : ∀ U, X.Separator Y K a b U ↔ U ∈ l) : hf.seps hs a b = l := by
  let : Std.Antisymm (fun U V : G ⧸ H => Y.dist a U < Y.dist a V) :=
    ⟨fun _ _ h h' => (Nat.lt_asymm h h').elim⟩
  let : Std.Irrefl (fun U V : G ⧸ H => Y.dist a U < Y.dist a V) :=
    ⟨fun _ => Nat.lt_irrefl _⟩
  exact (hf.ordered_seps hs a b).increasing.eq_of_mem_iff ho
    (fun U => (hf.mem_seps hs).trans (hm U))

theorem Forced.seps_self (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) (a : G) :
    hf.seps hs a a = [] := by
  refine hf.seps_eq hs .nil ?_
  intro U
  simp only [List.not_mem_nil, iff_false]
  intro hu
  have hc := hf.cross hs hu
  unfold Cross at hc
  rw [Y.self] at hc
  omega

theorem Forced.seps_same (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (hne : a ≠ b) (ha : At U a) (hb : At U b) : hf.seps hs a b = [U] := by
  refine hf.seps_eq hs (by simp) ?_
  intro V
  rw [List.mem_singleton]
  constructor
  · intro hv
    have hc := hf.cross hs hv
    unfold Cross at hc
    have hd := hs.same ha hb
    have hv' : At V a := Y.dist_zero.mp (by omega)
    exact hv'.symm.trans ha
  · rintro rfl
    exact .inl ⟨hne, ha, hb⟩

theorem Forced.seps_translate (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (t a b : G) : hf.seps hs (t * a) (t * b) = (hf.seps hs a b).map (fun U => t • U) := by
  refine hf.seps_eq hs ?_ ?_
  · rw [List.pairwise_map]
    simpa only [Y.dist_smul] using (hf.ordered_seps hs a b).increasing
  · intro V
    rw [List.mem_map]
    constructor
    · intro hv
      refine ⟨t⁻¹ • V, (hf.mem_seps hs).mpr ?_, smul_inv_smul t V⟩
      simpa only [inv_mul_cancel_left] using hv.smul t⁻¹
    · rintro ⟨U, hu, rfl⟩
      exact ((hf.mem_seps hs).mp hu).smul t

theorem Forced.seps_reverse (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (a b : G) : hf.seps hs b a = (hf.seps hs a b).reverse := by
  refine hf.seps_eq hs ?_ ?_
  · rw [List.pairwise_reverse]
    have ho := hf.ordered_seps hs a b
    refine (List.Pairwise.and_mem.mp ho.increasing).imp ?_
    rintro U V ⟨hu, hv, hlt⟩
    have h₁ := ho.through U hu
    have h₂ := ho.through V hv
    show Y.dist b V < Y.dist b U
    omega
  · intro U
    rw [List.mem_reverse, hf.mem_seps hs]
    exact ⟨Separator.symm, Separator.symm⟩

end K2148.Cay
