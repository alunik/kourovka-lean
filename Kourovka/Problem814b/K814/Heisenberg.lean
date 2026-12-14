import K814.Series
import K814.Closed

/-! # The integral Heisenberg group with its three-step isolated flag -/

namespace K814
namespace IntegralHeisenberg

/-- Coordinates (1,2), (2,3), (1,3) above the diagonal of a unitriangular matrix. -/
@[ext]
structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ

instance : One Triple := ⟨⟨0, 0, 0⟩⟩
instance : Mul Triple := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
instance : Inv Triple := ⟨fun a => ⟨-a.x, -a.y, a.x * a.y - a.z⟩⟩

@[simp] theorem one_x : (1 : Triple).x = 0 := rfl
@[simp] theorem one_y : (1 : Triple).y = 0 := rfl
@[simp] theorem one_z : (1 : Triple).z = 0 := rfl
@[simp] theorem mul_x (a b : Triple) : (a * b).x = a.x + b.x := rfl
@[simp] theorem mul_y (a b : Triple) : (a * b).y = a.y + b.y := rfl
@[simp] theorem mul_z (a b : Triple) : (a * b).z = a.z + b.z + a.x * b.y := rfl
@[simp] theorem inv_x (a : Triple) : a⁻¹.x = -a.x := rfl
@[simp] theorem inv_y (a : Triple) : a⁻¹.y = -a.y := rfl
@[simp] theorem inv_z (a : Triple) : a⁻¹.z = a.x * a.y - a.z := rfl

instance : Group Triple where
  mul_assoc a b c := by ext <;> simp only [mul_x, mul_y, mul_z] <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

/-- The third coordinate is additive on either coordinate plane. -/
private theorem coords (a : Triple) (n : ℤ) :
    (a ^ n).x = n * a.x ∧ (a ^ n).y = n * a.y ∧
      (a.x = 0 ∨ a.y = 0 → (a ^ n).z = n * a.z) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one]
    simp only [mul_x, mul_y, mul_z, ih.1, ih.2.1]
    refine ⟨by ring, by ring, ?_⟩
    intro h
    rw [ih.2.2 h]
    rcases h with hx | hy
    · rw [hx]
      ring
    · rw [hy]
      ring
  | pred n ih =>
    rw [zpow_sub, zpow_one]
    simp only [mul_x, mul_y, mul_z, inv_x, inv_y, inv_z, ih.1, ih.2.1]
    refine ⟨by ring, by ring, ?_⟩
    intro h
    rw [ih.2.2 h]
    rcases h with hx | hy
    · rw [hx]
      ring
    · rw [hy]
      ring

private def A : Triple := ⟨1, 0, 0⟩
private def B : Triple := ⟨0, 1, 0⟩
private def C : Triple := ⟨0, 0, 1⟩

private theorem generate : Group.FG Triple := by
  let S : Set Triple := {A, B, C}
  let D := Subgroup.closure S
  have ha : A ∈ D := Subgroup.subset_closure (by simp [S])
  have hb : B ∈ D := Subgroup.subset_closure (by simp [S])
  have hc : C ∈ D := Subgroup.subset_closure (by simp [S])
  refine Group.fg_iff.mpr ⟨S, ?_, by simp [S]⟩
  rw [eq_top_iff]
  intro g _
  have write : B ^ g.y * A ^ g.x * C ^ g.z = g := by
    obtain ⟨bx, by', bz⟩ := coords B g.y
    obtain ⟨ax, ay, az⟩ := coords A g.x
    obtain ⟨cx, cy, cz⟩ := coords C g.z
    ext <;> simp only [mul_x, mul_y, mul_z, bx, by', bz (.inl rfl),
      ax, ay, az (.inr rfl), cx, cy, cz (.inl rfl)] <;> simp [A, B, C]
  exact write ▸ D.mul_mem (D.mul_mem (D.zpow_mem hb g.y) (D.zpow_mem ha g.x)) (D.zpow_mem hc g.z)

private theorem comm (a b : Triple) :
    a*b*a⁻¹*b⁻¹ = (⟨0, 0, a.x*b.y - b.x*a.y⟩ : Triple) := by
  ext <;> simp only [mul_x, mul_y, mul_z, inv_x, inv_y, inv_z] <;> ring

private theorem nilpotent : Group.IsNilpotent Triple := by
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, ?_⟩
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_top_right_eq_bot_iff_le_center,
    Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_center_iff, commutatorElement_def, comm]
  intro g
  ext <;> simp [add_comm]

/-- A larger level corresponds to an earlier nonzero coordinate. -/
private def level (a b : Triple) : Prop :=
  (b.x = 0 → a.x = 0) ∧ (b.x = 0 → b.y = 0 → a.y = 0) ∧ (b = 1 → a = 1)

private theorem bottom (a : Triple) : level 1 a :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

private theorem isolated (a : Triple) (n : ℕ) (hn : 0 < n) : level a (a ^ n) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := coords a (n : ℤ)
  rw [zpow_natCast] at h
  have hx (hx : (a ^ n).x = 0) : a.x = 0 :=
    (mul_eq_zero.mp (h.1.symm.trans hx)).resolve_left hn'
  have hy (hy : (a ^ n).y = 0) : a.y = 0 :=
    (mul_eq_zero.mp (h.2.1.symm.trans hy)).resolve_left hn'
  refine ⟨hx, fun _ => hy, ?_⟩
  intro he
  have px := hx (by rw [he, one_x])
  have py := hy (by rw [he, one_y])
  have hz := h.2.2 (.inl px)
  rw [he, one_z] at hz
  exact Triple.ext px py ((mul_eq_zero.mp hz.symm).resolve_left hn')

/-- At each jump, use the leading coefficients of the other element and the
negative of the first element to cancel the leading coordinate. -/
private theorem rankOne (a b : Triple) (ha : a ≠ 1) (hab : level a b) (hba : level b a) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ ¬ level a (a ^ m * b ^ n) := by
  by_cases hx : a.x = 0
  · have bx := hba.1 hx
    by_cases hy : a.y = 0
    · have by' := hba.2.1 hx hy
      have hz : a.z ≠ 0 := fun h => ha (Triple.ext hx hy h)
      have bz : b.z ≠ 0 := fun h => ha (hab.2.2 (Triple.ext bx by' h))
      refine ⟨b.z, -a.z, bz, neg_ne_zero.mpr hz, ?_⟩
      intro h
      apply ha
      apply h.2.2
      obtain ⟨ax, ay, az⟩ := coords a b.z
      obtain ⟨px, py, pz⟩ := coords b (-a.z)
      ext <;> simp only [mul_x, mul_y, mul_z, one_x, one_y, one_z,
        ax, ay, az (.inl hx), px, py, pz (.inl bx), hx, hy, bx, by'] <;> ring
    · have by' : b.y ≠ 0 := fun h => hy (hab.2.1 bx h)
      refine ⟨b.y, -a.y, by', neg_ne_zero.mpr hy, ?_⟩
      intro h
      apply hy
      apply h.2.1
      · rw [mul_x, (coords a _).1, (coords b _).1, hx, bx]
        ring
      · rw [mul_y, (coords a _).2.1, (coords b _).2.1]
        ring
  · have bx : b.x ≠ 0 := fun h => hx (hab.1 h)
    refine ⟨b.x, -a.x, bx, neg_ne_zero.mpr hx, ?_⟩
    intro h
    apply hx
    apply h.1
    rw [mul_x, (coords a _).1, (coords b _).1]
    ring

private theorem flag : ISeries level where
  refl a := ⟨id, fun _ => id, id⟩
  trans h k :=
    ⟨fun hx => h.1 (k.1 hx),
      fun hx hy => h.2.1 (k.1 hx) (k.2.1 hx hy),
      fun e => h.2.2 (k.2.2 e)⟩
  total a b := by
    by_cases ha : a = 1
    · exact .inl (ha.symm ▸ bottom b)
    by_cases hb : b = 1
    · exact .inr (hb.symm ▸ bottom a)
    unfold level
    tauto
  bot := bottom
  sep _ h := h.2.2 rfl
  mul h k := by
    refine ⟨fun hx => ?_, fun hx hy => ?_, fun e => ?_⟩
    · rw [mul_x, h.1 hx, k.1 hx, add_zero]
    · rw [mul_y, h.2.1 hx hy, k.2.1 hx hy, add_zero]
    · rw [h.2.2 e, k.2.2 e, one_mul]
  inv a := ⟨fun hx => by rw [inv_x, hx, neg_zero],
    fun _ hy => by rw [inv_y, hy, neg_zero], fun e => by rw [e, inv_one]⟩
  iso := isolated
  central a b ha := by
    rw [comm]
    intro h
    have hx := h.1 rfl
    have hy := h.2.1 rfl rfl
    apply ha
    apply h.2.2
    ext <;> simp [hx, hy]
  rankOne := rankOne

private theorem ln : LN Triple := by
  let : Group.IsNilpotent Triple := nilpotent
  refine ⟨isMulTorsionFree_iff_not_isOfFinOrder.mpr ?_, fun _ _ => inferInstance⟩
  intro a ha hs
  obtain ⟨n, hn, eq⟩ := hs.exists_pow_eq_one
  have h := flag.iso a n hn
  rw [eq] at h
  exact ha (flag.sep a h)

end IntegralHeisenberg

open IntegralHeisenberg in
/-- A finitely generated torsion-free nilpotent group with an isolated central
rank-one series and a nontrivial commutator commuting with its first argument. -/
theorem heis : ∃ (H : Type) (_ : Group H) (_ : Group.FG H) (r : H → H → Prop) (a b c : H),
    LN H ∧ ISeries r ∧ a ≠ 1 ∧ c ≠ 1 ∧ Commute a c ∧ c = a*b*a⁻¹*b⁻¹ := by
  refine ⟨Triple, inferInstance, generate, level, A, B, C, ln, flag, ?_, ?_, ?_, ?_⟩
  · intro h
    have hx := congrArg Triple.x h
    simp [A] at hx
  · intro h
    have hz := congrArg Triple.z h
    simp [C] at hz
  · show A * C = C * A
    ext <;> simp [A, C]
  · rw [comm]
    ext <;> simp [A, B, C]

end K814
