import K1252.Power
import K1252.PeriodicBase

set_option autoImplicit false
noncomputable section
namespace K1252
variable {ι κ D : Type} [LinearOrder D]

def translateBy (z : ℤ) : Perm ℤ := MulOpposite.op (OrderIso.addRight z)

theorem match_one (Y : κ → Perm D) (p : D) :
    ∃ Z : κ → Perm ℤ, Agree 1 Y p Z 0 := by
  let z : κ → ℤ := fun i =>
    if p < act p (Y i) then 1 else if act p (Y i) < p then -1 else 0
  let Z : κ → Perm ℤ := fun i => translateBy (z i)
  refine ⟨Z,?_⟩
  intro w hw
  rcases short_word hw with rfl | ⟨i,rfl | rfl⟩
  · simp
  · rw [walk_of, walk_of]
    change act p (Y i) ≤ p ↔ 0 + z i ≤ (0 : ℤ)
    unfold z
    split_ifs <;> simp_all [not_lt, not_le, le_of_lt]
  · rw [← walk_le Y _ _ (FreeGroup.of i), ← walk_le Z _ _ (FreeGroup.of i),
      ← walk_mul, ← walk_mul, inv_mul_cancel, walk_one, walk_one, walk_of, walk_of]
    change p ≤ act p (Y i) ↔ (0 : ℤ) ≤ 0 + z i
    unfold z
    split_ifs <;> simp_all [not_lt, not_le, le_of_lt]

theorem small_pass [Finite ι] {T : κ → Term ι} {S : ι → Term κ}
    {L : ℕ} {P : PointTest κ} (h : Split T S) (he : Nonempty (ι ≃ κ))
    (ht : Tests T S P) (hl : LocalAt L P) (hs : Subsingleton κ ∨ L ≤ 1)
    (Y : κ → Perm D) (p : D) : P Y p := by
  obtain ⟨Z,hZ⟩ := match_one Y p
  have hb : ReverseOn (fun _ : Perm ℤ => True) := by
    intro α _ U V hsplit x _
    exact Periodic.base_reverse hsplit x
  have hpass := (ht Z).mp (hb.of_equiv h he Z fun _ => trivial) 0
  apply (hl Y p Z 0 ?_).mpr hpass
  intro w hw
  rcases hs with hs | hs
  · rcases word_of_subsingleton w with rfl | ⟨i,k,rfl⟩
    · simp
    · exact hZ.zpow _ (wlen_of i).le _
  · exact hZ w (hw.trans hs)

end K1252
