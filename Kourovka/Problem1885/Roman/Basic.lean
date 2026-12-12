import Roman.Defs

open scoped Pointwise
namespace Roman
variable {G H : Type*} [Group G] [Group H]

theorem RatSet.singleton (a : G) : RatSet {a} := .finite (Set.finite_singleton a)

theorem RatSet.powers (a : G) : RatSet (Set.range fun n : ℕ => a ^ n) := by
  rw [← Submonoid.coe_powers, Submonoid.powers_eq_closure]
  exact (singleton a).star

theorem RatSet.subgroup {A : Subgroup G} (h : A.FG) : RatSet (A : Set G) := by
  obtain ⟨s, hs, hf⟩ := A.toSubmonoid.fg_iff.mp ((Subgroup.fg_iff_submonoid_fg A).mp h)
  change RatSet (A.toSubmonoid : Set G)
  rw [← hs]
  exact (RatSet.finite hf).star

theorem RatSet.inv {s : Set G} (h : RatSet s) : RatSet s⁻¹ := by
  induction h with
  | finite hf => exact .finite hf.inv
  | union _ _ i j => rw [Set.union_inv]; exact i.union j
  | mul _ _ i j => rw [mul_inv_rev]; exact j.mul i
  | star _ i => rw [← Submonoid.coe_inv, ← Submonoid.closure_inv]; exact i.star

theorem RatSet.image (f : G →* H) {s : Set G} (h : RatSet s) : RatSet (f '' s) := by
  induction h with
  | finite hf => exact .finite (hf.image f)
  | union _ _ i j => rw [Set.image_union]; exact i.union j
  | mul _ _ i j => rw [Set.image_mul]; exact i.mul j
  | star _ i => rw [← Submonoid.coe_map, MonoidHom.map_mclosure]; exact i.star

end Roman
