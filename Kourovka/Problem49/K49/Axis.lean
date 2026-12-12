import K49.Center
noncomputable section
namespace K49.Transport
variable {G : Type} [Group G] {k : ℕ} {d : Data G k}
variable (t : Transport d)

/-- Construct the automorphism associated with an integral cocycle. -/
theorem integral (u : E) (hi : ∀ g, ∃ x, d.C x ∧ d.z x = u - rho (d.lin g) (d.neg g) u) :
    ∃ a, FixedN d a ∧ t.z a = (2 : ℕ) • u := by
  choose f hf hz using hi
  have fm (g h : G) : f (g*h) = f g * (g * f h * g⁻¹) := by
    apply d.z_inj (hf _) (d.c_mul (hf _) (d.c_conj g (hf _)))
    rw [d.z_mul (hf _) (d.c_conj g (hf _)), d.z_conj g (hf _), hz, hz, hz,
      d.lin_mul,d.neg_mul,rho_mul,rho_sub]
    abel
  have fn (g : G) (hg : d.N g) : f g = 1 := by
    apply d.z_inj (hf _) d.c_one
    obtain ⟨hl,hb⟩ := (d.n_iff _).mp hg
    rw [hz,hl,hb,rho_one,sub_self,d.z_one]
  have fc (c g : G) (hc : d.C c) : f (c*g) = f g := by
    apply d.z_inj (hf _) (hf _)
    obtain ⟨hl,hb⟩ := (d.n_iff _).mp (d.cn hc)
    simp only [hz,d.lin_mul,d.neg_mul,hl,hb,one_mul,Bool.false_xor]
  let a : MulAut G :=
    { toFun := fun g => f g * g
      invFun := fun g => (f g)⁻¹ * g
      left_inv := fun g => by dsimp only; rw [fc _ _ (hf g),inv_mul_cancel_left]
      right_inv := fun g => by dsimp only; rw [fc _ _ (d.c_inv (hf g)),mul_inv_cancel_left]
      map_mul' := fun g h => by rw [fm]; group }
  have ha : FixedN d a := by
    intro g hg
    change f g*g = g
    rw [fn g hg,one_mul]
  refine ⟨a,ha,?_⟩
  have he : t.param a = u := by
    apply t.param_eq ha
    intro g
    change d.z (f g * g * g⁻¹) = _
    rw [mul_inv_cancel_right,hz]
  rw [z,he]

theorem axis (s : ℚ) : (∃ a, FixedN d a ∧ t.z a = s • e) ↔ ∃ m : ℤ, s = m := by
  have hd : (2 : ℕ) • ((s/2) • e) = s • e := by
    rw [two_smul,← add_smul,show s/2+s/2=s by ring]
  constructor
  · rintro ⟨a,ha,he⟩
    have hh : t.param a = (s/2) • e :=
      nsmul_right_injective (show (2 : ℕ) ≠ 0 by decide) (he.trans hd.symm)
    obtain ⟨g,hg,hb⟩ := d.onto exchange49
    have hD : det exchange49 = -1 := by norm_num [det,D,exchange49,p,q]
    apply (d.axis s).mp
    refine ⟨_,t.fixedN_diff ha g,?_⟩
    rw [t.param_spec ha,hh,hg,rho_axis,hD,← sub_smul]
    congr 1
    push_cast
    ring
  · intro hs
    rw [← hd]
    apply t.integral
    intro g
    rw [rho_axis,← sub_smul]
    apply (d.axis _).mpr
    rcases det_pm (d.lin g) with h|h
    · exact ⟨0,by rw [h]; push_cast; ring⟩
    · obtain ⟨m,hm⟩ := hs
      exact ⟨m,by rw [h,hm]; push_cast; ring⟩

end K49.Transport
