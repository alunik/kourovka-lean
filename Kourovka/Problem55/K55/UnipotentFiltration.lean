import K55.UnipotentWeights

/-!
The filtration defined by repeated differences. Its first term is stable under
the entire cyclic extension because it uses all m-th powers in H.
-/

noncomputable section

namespace K55.Unipotent
open Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  (ρ : Γ →* (E ≃ₗ[K] E)) (m : ℕ)

def step (W : Submodule K E) : Submodule K E where
  carrier := {x | ∀ h : H, ρ (Γ.ι (h^m)) x - x ∈ W}
  zero_mem' := by intro h; simp
  add_mem' := by
    intro x y hx hy h
    rw [map_add, add_sub_add_comm]
    exact W.add_mem (hx h) (hy h)
  smul_mem' := by
    intro a x hx h
    rw [map_smul, ← smul_sub]
    exact W.smul_mem a (hx h)

def piece : ℕ → Submodule K E
  | 0 => ⊥
  | d+1 => step ρ m (piece d)

@[simp] theorem piece_zero : piece ρ m 0 = ⊥ := rfl

theorem mem_piece_succ (d : ℕ) (x : E) :
    x ∈ piece ρ m (d+1) ↔ ∀ h : H, ρ (Γ.ι (h^m)) x - x ∈ piece ρ m d := Iff.rfl

theorem mem_piece_one (x : E) :
    x ∈ piece ρ m 1 ↔ ∀ h : H, ρ (Γ.ι (h^m)) x = x := by
  simp [mem_piece_succ, sub_eq_zero]

theorem piece_mono : Monotone (piece ρ m) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    exact fun h => ih (hx h)

private lemma move_first (g : Γ) {x : E} (hx : x ∈ piece ρ m 1) :
    ρ g x ∈ piece ρ m 1 := by
  rw [mem_piece_one] at hx ⊢
  intro h
  obtain ⟨k,hk⟩ := Γ.ι_conjugate g h
  have e : SemiconjBy g (Γ.ι k) (Γ.ι h) := hk.symm
  rw [← eval_mul, map_pow Γ.ι, ← (e.pow_right m).eq, ← map_pow Γ.ι, eval_mul, hx]

private lemma first_map (g : Γ) :
    (piece ρ m 1).map (ρ g).toLinearMap = piece ρ m 1 := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact move_first ρ m g hx
  · intro x hx
    refine ⟨ρ g⁻¹ x, move_first ρ m g⁻¹ hx, ?_⟩
    change ρ g (ρ g⁻¹ x) = x
    rw [← eval_mul, mul_inv_cancel, map_one]
    rfl

def quotientAction :
    Γ →* ((E ⧸ piece ρ m 1) ≃ₗ[K] (E ⧸ piece ρ m 1)) where
  toFun g := Submodule.Quotient.equiv _ _ (ρ g) (first_map ρ m g)
  map_one' := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := (piece ρ m 1).mkQ_surjective y
    change (piece ρ m 1).mkQ (ρ 1 x) = (piece ρ m 1).mkQ x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := (piece ρ m 1).mkQ_surjective y
    change (piece ρ m 1).mkQ (ρ (g*h) x) = (piece ρ m 1).mkQ (ρ g (ρ h x))
    rw [eval_mul]

private lemma lift_piece (r d : ℕ) (x : E)
    (hx : (piece ρ m 1).mkQ x ∈ piece (quotientAction ρ m) r d) :
    x ∈ piece ρ (m*r) (d+1) := by
  induction d generalizing x with
  | zero =>
    rw [piece_zero, Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ,
      mem_piece_one] at hx
    rw [mem_piece_one]
    intro h
    rw [Nat.mul_comm, pow_mul]
    exact hx (h^r)
  | succ d ih =>
    rw [mem_piece_succ] at hx ⊢
    intro h
    apply ih
    rw [map_sub, pow_mul]
    exact hx (h^m)

/-- A common finite filtration with trivial action on each layer. -/
theorem exists_filtration [FiniteDimensional K E] [IsAlgClosed K] :
    ∃ m d : ℕ, 0 < m ∧ piece ρ m d = ⊤ := by
  suffices ∀ n : ℕ, finrank K E = n → ∃ m d : ℕ, 0 < m ∧ piece ρ m d = ⊤ from
    this _ rfl
  intro n hn
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases he : Nontrivial E
    · obtain ⟨m,v,hm,hv,hfix⟩ := exists_power_fixed ρ
      have hmem := (mem_piece_one ρ m v).mpr hfix
      have : Nontrivial (piece ρ m 1) :=
        ⟨⟨⟨v,hmem⟩, 0, fun e => hv (congrArg Subtype.val e)⟩⟩
      have hlt : finrank K (E ⧸ piece ρ m 1) < n := by
        have hpos := finrank_pos (R := K) (M := piece ρ m 1)
        have hdim := (piece ρ m 1).finrank_quotient_add_finrank
        omega
      obtain ⟨r,d,hr,hd⟩ := ih _ hlt (quotientAction ρ m) rfl
      refine ⟨m*r, d+1, Nat.mul_pos hm hr, top_unique ?_⟩
      intro x _
      apply lift_piece ρ m r d x
      rw [hd]
      exact Submodule.mem_top
    · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp he
      exact ⟨1,0,by decide,Subsingleton.elim _ _⟩

end K55.Unipotent
