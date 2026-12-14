import K814.Closed
import K814.Rank

namespace K814

variable {G H : Type} [Group G] [Group H]

/-- A single normal-closure membership uses only finitely many conjugators.
In any subgroup containing these and the seed, the same membership holds. -/
theorem normal_finite_support {u v : H}
    (hu : u ∈ Subgroup.normalClosure ({v} : Set H)) :
    ∃ S : Set H, S.Finite ∧ ∀ B : Subgroup H, S ⊆ B →
      ∀ y : B, y.val = v →
      ∃ x : B, x.val = u ∧ x ∈ Subgroup.normalClosure ({y} : Set B) := by
  change u ∈ Subgroup.closure (Group.conjugatesOfSet ({v} : Set H)) at hu
  induction hu using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨a, ha, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hw
    obtain rfl : a = v := ha
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    refine ⟨{c}, Set.finite_singleton _, ?_⟩
    intro B hB y hy
    let z : B := ⟨c, hB (Set.mem_singleton _)⟩
    refine ⟨z * y * z⁻¹, ?_, Subgroup.conjugatesOfSet_subset_normalClosure ?_⟩
    · change c * y.val * c⁻¹ = _
      rw [hy]
    · exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨y, Set.mem_singleton _, isConj_iff.mpr ⟨z, rfl⟩⟩
  | one =>
    refine ⟨∅, Set.finite_empty, ?_⟩
    intro B _ y _
    exact ⟨1, rfl, Subgroup.one_mem _⟩
  | mul a b _ _ ia ib =>
    obtain ⟨S, hS, hs⟩ := ia
    obtain ⟨T, hT, ht⟩ := ib
    refine ⟨S ∪ T, hS.union hT, ?_⟩
    intro B hB y hy
    obtain ⟨x, hx, hxm⟩ := hs B (fun _ h => hB (Or.inl h)) y hy
    obtain ⟨z, hz, hzm⟩ := ht B (fun _ h => hB (Or.inr h)) y hy
    exact ⟨x * z, congrArg₂ (· * ·) hx hz, Subgroup.mul_mem _ hxm hzm⟩
  | inv a _ ia =>
    obtain ⟨S, hS, hs⟩ := ia
    refine ⟨S, hS, ?_⟩
    intro B hB y hy
    obtain ⟨x, hx, hxm⟩ := hs B hB y hy
    exact ⟨x⁻¹, congrArg Inv.inv hx, Subgroup.inv_mem _ hxm⟩

/-- In an extension in the class, finite conjugator support lets closedness
bring a witness back while fixing the two parameters. -/
theorem R_reflect (h : Closed G) (h' : LN H)
    (f : G →* H) (hf : Function.Injective f) (x y : G) :
    R (f x) (f y) ↔ R x y := by
  refine ⟨?_, R_push f⟩
  rintro ⟨n, hn, hu⟩
  obtain ⟨S, hS, hs⟩ := normal_finite_support hu
  let T : Set H := insert (f x) (insert (f y) S)
  let B : Subgroup H := Subgroup.closure T
  have hB : B.FG := (Subgroup.fg_iff B).mpr
    ⟨T, rfl, (hS.insert (f y)).insert (f x)⟩
  let x' : B := ⟨f x, Subgroup.subset_closure (by simp [T])⟩
  let y' : B := ⟨f y, Subgroup.subset_closure (by simp [T])⟩
  have hSB : S ⊆ B := fun _ hz => Subgroup.subset_closure (Or.inr (Or.inr hz))
  obtain ⟨w, hw, hwm⟩ := hs B hSB y' rfl
  have hw' : w = x' ^ n := Subtype.ext (by simpa [x'] using hw)
  have hr : R x' y' := ⟨n, hn, hw' ▸ hwm⟩
  obtain ⟨i, _, hfix⟩ := h.2 h' f hf B hB {x, y} (by simp)
  have hr' := R_push i hr
  rwa [hfix x (by simp) x' rfl, hfix y (by simp) y' rfl] at hr'

end K814
