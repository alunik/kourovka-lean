import K1352.SumFacts

/-! Mixed children factor through the binary sum. Splitting one variable
gives a third summand that can carry the compensating translation. We need
only one transfer because the two split summands occur through their sum. -/

namespace K1352.Forest
noncomputable section
variable {I X : Type} {T : I → Theory} (F : Forest T X) [AddCommGroup X]
variable (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y)
include hadd

theorem focus_map {f : X → X} (hf : Endo F.m f) (n : ℕ) (t x : X) :
    f (F.focus n t x) = F.focus n (f t) x := by
  suffices h : f ∘ F.focus n t = F.focus n (f t) from congrFun h x
  apply F.ext_endo (fun i => (hf i).comp (F.endo_focus _ _ i)) (F.endo_focus _ _)
  intro k
  by_cases h : k = n
  · subst k
    simp
  · simp only [Function.comp_apply, F.focus_away _ h, F.sum_map_zero hadd hf]

private theorem sum_as_real {y t : X} {a b : ℕ} (ha : ¬ F.avoids a y)
    (e : y = F.focus b t y) : ∃ v : F.Unary, y = F.real v t := by
  let z := F.focus b (F.v 0) y
  have hs : F.supported z {0} := by
    intro f g hf hg he
    unfold z
    rw [F.focus_map hadd hf, F.focus_map hadd hg, he 0 (by simp)]
  have he : y = F.sub (fun _ => t) z := by
    unfold z
    rw [F.focus_map hadd (F.endo_sub _), F.sub_v]
    exact e
  have hng : ¬ F.ground z := by
    intro h
    apply ha
    intro f g hf hg _
    rw [he]
    exact h (f ∘ F.sub (fun _ => t)) (g ∘ F.sub (fun _ => t))
      (fun i => (hf i).comp (F.endo_sub _ i)) (fun i => (hg i).comp (F.endo_sub _ i))
      (by simp)
  exact ⟨⟨z,hs,hng⟩,he⟩

theorem sum_pair_support (u : F.Unary) (a b : ℕ) :
    F.supported (F.real u (F.v a + F.v b)) {a,b} := by
  apply F.sum_real_supported
  intro f g hf hg he
  rw [hadd _ hf, hadd _ hg, he a (by simp), he b (by simp)]

-- First split b into b+z. Move a fresh w between a and z, leaving b
-- untouched. The resulting child is again a child of the split parent.
private theorem transfer_avoids {u : F.Unary} {a b z w : ℕ} {y : X}
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (haw : a ≠ w) (hbw : b ≠ w) (hzw : z ≠ w)
    (hy : y ∈ F.kids (F.real u (F.v a + F.v b)))
    (ha : ¬ F.avoids a y) (hb : ¬ F.avoids b y) :
    F.avoids w (F.shear z (-F.v w) (F.shear a (F.v w) (F.shear b (F.v z) y))) := by
  have az := F.sum_avoids_var haz.symm
  have bz := F.sum_avoids_var hbz.symm
  have aw := F.sum_avoids_var haw.symm
  have bw := F.sum_avoids_var hbw.symm
  have zw := F.sum_avoids_var hzw.symm
  have h₁ := F.shear_kid hadd hab bz az hy ha
  have d₁ := (F.shear_dep hadd bz bz y).mpr hb
  have h₂ := F.shear_kid hadd hab.symm aw bw h₁ d₁
  have d₂ := (F.shear_dep hadd aw bw _).mpr d₁
  have h₃ := F.shear_kid hadd hbz (F.sum_avoids_neg hadd zw)
    (F.sum_avoids_neg hadd bw) h₂ d₂
  have eq : F.shear z (-F.v w) (F.shear a (F.v w)
      (F.shear b (F.v z) (F.real u (F.v a + F.v b)))) =
      F.shear b (F.v z) (F.real u (F.v a + F.v b)) := by
    simp only [F.sum_real_map (F.endo_shear _ _), hadd _ (F.endo_shear _ _),
      F.shear_at, F.shear_away _ hab, F.shear_away _ hab.symm, F.shear_away _ haz,
      F.shear_away _ hbz, F.shear_away _ haz.symm, F.shear_away _ hzw.symm]
    apply congrArg (F.real u)
    rw [add_assoc, ← add_assoc (F.v b), add_comm (F.v b + F.v z) (-F.v w),
      add_neg_cancel_left]
  rw [eq] at h₃
  have hp := F.sum_avoids_of_supported (F.sum_pair_support hadd u a b)
    (show w ∉ ({a,b} : Set ℕ) by simp [haw.symm, hbw.symm])
  exact F.kid_support (F.shear_avoids hadd b (F.sum_avoids_var hzw) hp) h₃

-- Specialize the split parameter to zero. Independence of the transferred
-- parameter permits evaluating it both at zero and at -a.
private theorem transfer_factor {a b z w : ℕ} {y : X}
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (haw : a ≠ w) (hbw : b ≠ w) (hzw : z ≠ w)
    (hs : F.supported y {a,b})
    (h : F.avoids w (F.shear z (-F.v w) (F.shear a (F.v w) (F.shear b (F.v z) y)))) :
    y = F.focus b (F.v a + F.v b) y := by
  let d (t : X) := F.sub (fun k => if k = z then 0 else if k = w then t else F.v k)
  have hd (t : X) : Endo F.m (d t) := F.endo_sub _
  have eq := h _ _ (hd 0) (hd (-F.v a)) (by
    intro k hk
    simp [d, show k ≠ w from hk])
  have ev (t : X) : d t (F.shear z (-F.v w) (F.shear a (F.v w) (F.shear b (F.v z) y))) =
      F.sub (fun k => if k = a then F.v a + t else F.v b + -t) y := by
    refine hs (d t ∘ F.shear z (-F.v w) ∘ F.shear a (F.v w) ∘ F.shear b (F.v z)) _
      (fun i => (hd t i).comp ((F.endo_shear _ _ i).comp
        ((F.endo_shear _ _ i).comp (F.endo_shear _ _ i)))) (F.endo_sub _) ?_
    intro k hk
    have hcase : k = a ∨ k = b := by simpa using hk
    rcases hcase with he | he <;> subst k <;>
      simp only [Function.comp_apply, hadd _ (F.endo_shear _ _), F.shear_at,
        F.shear_away _ hab, F.shear_away _ hab.symm, F.shear_away _ haz,
        F.shear_away _ hbz, F.shear_away _ haz.symm, F.shear_away _ hzw.symm,
        hadd _ (hd _), F.sum_map_neg hadd (hd _)] <;>
      simp [d, haz, haw, hbz, hbw, hzw.symm, hab.symm]
  rw [ev, ev] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · refine hs id _ (fun _ => Pres.ident _) (F.endo_sub _) ?_
    intro k hk
    have hcase : k = a ∨ k = b := by simpa using hk
    rcases hcase with he | he <;> subst k <;> simp [hab.symm]
  · refine hs _ _ (F.endo_sub _) (F.endo_focus _ _) ?_
    intro k hk
    have hcase : k = a ∨ k = b := by simpa using hk
    rcases hcase with he | he <;> subst k <;> simp [focus, hab, hab.symm, add_comm]

theorem sum_binary_factor {u : F.Unary} {a b : ℕ} {y : X} (hab : a ≠ b)
    (hy : y ∈ F.kids (F.real u (F.v a + F.v b)))
    (ha : ¬ F.avoids a y) (hb : ¬ F.avoids b y) :
    ∃ v : F.Unary, y = F.real v (F.v a + F.v b) := by
  let z := a + b + 1
  let w := a + b + 2
  have haz : a ≠ z := by unfold z; omega
  have hbz : b ≠ z := by unfold z; omega
  have haw : a ≠ w := by unfold w; omega
  have hbw : b ≠ w := by unfold w; omega
  have hzw : z ≠ w := by unfold z w; omega
  have h := F.transfer_avoids hadd hab haz hbz haw hbw hzw hy ha hb
  have hs := F.kid_support (F.sum_pair_support hadd u a b) hy
  exact F.sum_as_real hadd ha (F.transfer_factor hadd hab haz hbz haw hbw hzw hs h)

end
end K1352.Forest
