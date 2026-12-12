import K55.SlopeObserved
import K55.ArrayData

/-! The rational weights of a local factor give the required translations on H. -/

noncomputable section
set_option autoImplicit false
namespace K55

private lemma zpow_next (g : H) (i : ℤ) : g^(i+1) = g * g^i := by
  rw [add_comm,zpow_add,zpow_one]

private lemma shift_iterate (g : H) (a : H → Prop) (f : H → ℚ) (r : ℚ)
    (ha : ∀ h, a (g * h) ↔ a h) (hf : ∀ h, a h → f (g*h) = f h + r)
    (h : H) (hh : a h) (n : ℤ) :
    a (g^n * h) ∧ f (g^n * h) = f h + r * n := by
  induction n using Int.induction_on with
  | zero => simpa using hh
  | succ i ih =>
    rw [zpow_next,mul_assoc]
    refine ⟨(ha _).mpr ih.1,?_⟩
    rw [hf _ ih.1,ih.2]
    push_cast
    ring
  | pred i ih =>
    have he : g * (g^(-(i:ℤ)-1)*h) = g^(-(i:ℤ))*h := by
      rw [← mul_assoc,← zpow_next,sub_add_cancel]
    have h' := (ha (g^(-(i:ℤ)-1)*h)).mp (by rw [he]; exact ih.1)
    refine ⟨h',?_⟩
    have e := hf _ h'
    rw [he,ih.2] at e
    push_cast at e ⊢
    linarith

private lemma center_iterate {X : Type*} (f : H → X) (hf : ∀ h, f (H.Z*h) = f h)
    (h k : H) (he : H.exps h = H.exps k) : f h = f k := by
  have e : H.Z ^ (k.z-h.z) * h = k := by
    rw [H.Z_zpow]
    apply H.ext
    · simpa [H.exps] using congrArg Prod.fst he
    · simpa [H.exps] using congrArg Prod.snd he
    · simp
  have h0 (n : ℤ) : f (H.Z ^ n * h) = f h := by
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_next,mul_assoc,hf,ih]
    | pred i ih =>
      rw [← hf,← mul_assoc,← zpow_next,sub_add_cancel,ih]
  rw [← e,h0]

namespace ArrayData
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {R : Subring K}
    {α β : K ≃+* K} {m : ℕ} {q : K} {c e : ℕ → K} {A : Set ℕ}
    (B : ArrayData R α β m q c e A V)
    {w : SlopePlace K} {t : Plane} (W : GlobalWeight w B.P B.Q t)

lemma global_shift {n : ℕ} (hn : n ∈ A) (h2 : w.v (2 : K) = 1)
    (hc : c n ≠ 0) (he : e n ≠ 0) {i j : ℤ}
    (hi : logWeight w.θ (w.v (c n)) = i) (hj : logWeight w.θ (w.v (e n)) = j) :
    Grid.Shift W.toObserved (B.w n) m (t + ((i : ℚ), (j : ℚ))) := by
  have h2' : (2 : K) ≠ 0 := by intro h; simp [h] at h2
  let a (h : H) := B.w n h ≠ 0
  let f (h : H) := W.val (B.w n h)
  have h0 (h : H) : f (H.Z*h) = f h := by
    unfold f
    rw [B.zeq n hn,W.unit _ h2]
  have hZ (h : H) : a (H.Z*h) = a h := by
    unfold a
    rw [B.zeq n hn]
    simp [h2']
  have hX (h : H) : a (H.X^m*h) ↔ a h := by
    unfold a
    rw [B.xeq n hn]
    simp [hc]
  have hY (h : H) : a (H.Y^m*h) ↔ a h := by
    unfold a
    rw [B.yeq n hn]
    simp [he]
  have fX (h : H) (hh : a h) : f (H.X^m*h) = f h + (t.1 + i) := by
    unfold f
    have hne : B.P (B.w n h) ≠ 0 := by simpa using (show B.w n h ≠ 0 from hh)
    rw [B.xeq n hn,W.scalar _ _ hc hi _ hne,W.left _ hh,add_assoc]
  have fY (h : H) (hh : a h) : f (H.Y^m*h) = f h + (t.2 + j) := by
    unfold f
    have hne : B.Q (B.w n h) ≠ 0 := by simpa using (show B.w n h ≠ 0 from hh)
    rw [B.yeq n hn,W.scalar _ _ he hj _ hne,W.right _ hh,add_assoc]

  constructor
  · obtain ⟨h,hh⟩ := B.survives n hn
    exact ⟨h,(W.active _).mpr hh⟩
  · intro h k hk
    rw [W.active,W.active]
    exact ⟨Iff.of_eq (center_iterate a hZ h k hk),center_iterate f h0 h k hk⟩
  · intro h k s u hx hy hh
    have h1 := shift_iterate _ _ _ _ hX fX h ((W.active _).mp hh) s
    have h2 := shift_iterate _ _ _ _ hY fY _ h1.1 u
    let g := (H.Y^m)^u * ((H.X^m)^s * h)
    have hk : k.exps = g.exps := by
      have hX' : H.X^m = (⟨m,0,0⟩ : H) := by rw [← zpow_natCast,H.X_zpow]
      have hY' : H.Y^m = (⟨0,m,0⟩ : H) := by rw [← zpow_natCast,H.Y_zpow]
      unfold g
      rw [H.exps_mul,H.exps_mul,H.exps_zpow,H.exps_zpow,hX',hY']
      apply Prod.ext <;> simp [H.exps,hx,hy] <;> ring
    show f k = f h + Grid.pair _ _
    rw [center_iterate f h0 k g hk]
    unfold g
    rw [h2.2,h1.2,add_assoc]
    rfl

end ArrayData
end K55
