import K1810.Defs

/-! Two order-three permutations of the affine plane with overlapping
orbits. The triangular group is given directly in coordinates. -/

set_option autoImplicit false

namespace K1810.Example

abbrev Point := ZMod 3 × ZMod 3

@[ext] structure Q where
  c : ZMod 3
  d : ZMod 3
  e : ZMod 3
  deriving Fintype

private def qmul (p q : Q) : Q := ⟨q.c + p.c, q.d + p.d, q.e + p.d * q.c + p.e⟩
private def qinv (p : Q) : Q := ⟨-p.c, -p.d, p.d * p.c - p.e⟩
private def qone : Q := ⟨0, 0, 0⟩

instance : Group Q where
  mul := qmul
  one := qone
  inv := qinv
  mul_assoc a b c := by
    change qmul (qmul a b) c = qmul a (qmul b c)
    ext <;> simp only [qmul] <;> ring
  one_mul a := by
    change qmul qone a = a
    ext <;> simp [qmul, qone]
  mul_one a := by
    change qmul a qone = a
    ext <;> simp [qmul, qone]
  inv_mul_cancel a := by
    change qmul (qinv a) a = qone
    ext <;> simp only [qmul, qinv, qone] <;> ring

private def pointAct (p : Q) (k : Point) : Point :=
  (k.1 + p.c, k.2 + p.d * k.1 + p.e)

instance : MulAction Q Point where
  smul := pointAct
  one_smul k := by
    change pointAct qone k = k
    ext <;> simp [pointAct, qone]
  mul_smul p q k := by
    change pointAct (qmul p q) k = pointAct p (pointAct q k)
    ext <;> simp only [pointAct, qmul] <;> ring

theorem Q_card : Nat.card Q = 3 ^ 3 := by
  let e : Q ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
    ⟨fun p => (p.c, p.d, p.e), fun t => ⟨t.1,t.2.1,t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem Q_pgroup : IsPGroup 3 Q := IsPGroup.of_card Q_card

instance : Group.IsNilpotent Q := Q_pgroup.isNilpotent

theorem Q_solvable : Group.IsSolvable Q := inferInstance

private theorem Q_subnormal (K : Subgroup Q) : K.IsSubnormal := by
  induction K using WellFoundedGT.induction with
  | ind K ih =>
    by_cases h : K = ⊤
    · rw [h]
      exact .top
    · have hl := Group.normalizerCondition_of_isNilpotent K (lt_of_le_of_ne le_top h)
      exact .step _ _ hl.le (ih _ hl) (Subgroup.normal_subgroupOf_of_le_normalizer le_rfl)

def x : Q := ⟨1,0,0⟩
def y : Q := ⟨1,1,0⟩
def i : Point := (0,0)
def j : Point := (1,0)
def X : Subgroup Q := Subgroup.zpowers x
def Y : Subgroup Q := Subgroup.zpowers y

theorem X_sn : X.IsSubnormal := Q_subnormal X
theorem Y_sn : Y.IsSubnormal := Q_subnormal Y

theorem xi : x • i = j := rfl
theorem yi : y • i = j := rfl

theorem x_mem : x ∈ X := Subgroup.mem_zpowers x
theorem y_mem : y ∈ Y := Subgroup.mem_zpowers y

private theorem comm_gen (g : Q) (p : Subgroup.zpowers g) :
    (p : Q) * g = g * p := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp p.property
  rw [← hn]
  simpa only [zpow_one] using zpow_mul_comm g n 1

theorem comm_x (p : X) : (p : Q) * x = x * p := comm_gen x p
theorem comm_y (p : Y) : (p : Q) * y = y * p := comm_gen y p

/-- The three coordinate axes arise from x, x⁻¹y, and a commutator. -/
theorem XY_top : X ⊔ Y = ⊤ := by
  have hx : x ∈ X ⊔ Y := Subgroup.mem_sup_left x_mem
  have hy : y ∈ X ⊔ Y := Subgroup.mem_sup_right y_mem
  have hd : (⟨0,1,0⟩ : Q) ∈ X ⊔ Y := (X ⊔ Y).mul_mem ((X ⊔ Y).inv_mem hx) hy
  have he : (⟨0,0,1⟩ : Q) ∈ X ⊔ Y :=
    (X ⊔ Y).mul_mem ((X ⊔ Y).mul_mem hy hx) ((X ⊔ Y).inv_mem ((X ⊔ Y).mul_mem hx hy))
  have vals : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have hc' : ∀ a : ZMod 3, (⟨a,0,0⟩ : Q) ∈ X ⊔ Y := by
    intro a
    rcases vals a with rfl | rfl | rfl
    · exact (X ⊔ Y).one_mem
    · exact hx
    · exact (X ⊔ Y).mul_mem hx hx
  have hd' : ∀ b : ZMod 3, (⟨0,b,0⟩ : Q) ∈ X ⊔ Y := by
    intro b
    rcases vals b with rfl | rfl | rfl
    · exact (X ⊔ Y).one_mem
    · exact hd
    · exact (X ⊔ Y).mul_mem hd hd
  have he' : ∀ c : ZMod 3, (⟨0,0,c⟩ : Q) ∈ X ⊔ Y := by
    intro c
    rcases vals c with rfl | rfl | rfl
    · exact (X ⊔ Y).one_mem
    · exact he
    · exact (X ⊔ Y).mul_mem he he
  apply top_unique
  rintro ⟨a,b,c⟩ _
  have h := (X ⊔ Y).mul_mem ((X ⊔ Y).mul_mem (hc' a) (hd' b)) (he' c)
  change qmul (qmul ⟨a,0,0⟩ ⟨0,b,0⟩) ⟨0,0,c⟩ ∈ X ⊔ Y at h
  simpa [qmul] using h

theorem x_ne (k : Point) : k ≠ x • k := by
  intro h
  have he : k.1 = k.1 + 1 := congrArg Prod.fst h
  exact one_ne_zero (add_left_cancel (he.symm.trans (add_zero k.1).symm))

theorem y_ne (k : Point) : k ≠ y • k := by
  intro h
  have he : k.1 = k.1 + 1 := congrArg Prod.fst h
  exact one_ne_zero (add_left_cancel (he.symm.trans (add_zero k.1).symm))

private theorem three_cycle (g : Q) (h : g ^ 3 = 1)
    (hne : ∀ k : Point, k ≠ g • k) (k : Point) :
    Three {l | ∃ p : Subgroup.zpowers g, p • k = l} := by
  have h2 : k ≠ g • (g • k) := by
    intro he
    apply hne k
    calc
      k = g ^ 3 • k := by rw [h, one_smul]
      _ = g • (g • (g • k)) := by rw [pow_succ', pow_two, mul_smul, mul_smul]
      _ = g • k := congrArg (g • ·) he.symm
  refine ⟨k, g • k, g • (g • k), hne k, hne _, h2, ?_⟩
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p,rfl⟩
    change (p : Q) • k = k ∨ (p : Q) • k = g • k ∨ (p : Q) • k = g • (g • k)
    obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr p.property
    change g ^ n = (p : Q) at hn
    rw [← hn, pow_eq_pow_mod n h]
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with hn | hn | hn <;> simp [hn, pow_two, mul_smul]
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨⟨g,Subgroup.mem_zpowers g⟩, rfl⟩
    · refine ⟨⟨g*g, (Subgroup.zpowers g).mul_mem (Subgroup.mem_zpowers g)
        (Subgroup.mem_zpowers g)⟩, ?_⟩
      exact mul_smul g g k

theorem three_X (k : Point) : Three {l | ∃ p : X, p • k = l} :=
  three_cycle x (by rfl) x_ne k

theorem three_Y (k : Point) : Three {l | ∃ p : Y, p • k = l} :=
  three_cycle y (by rfl) y_ne k

private theorem no_four {S : Set Point} (ht : Three S) {a b c d : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  obtain ⟨u,v,w,_,_,_,rfl⟩ := ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
  grind

theorem not_three_Q : ¬ Three {k | ∃ p : Q, p • i = k} := by
  intro ht
  apply no_four ht (a := i) (b := j) (c := (2,0)) (d := (2,1))
    ⟨1, one_smul _ _⟩ ⟨x, xi⟩ ⟨x*x, rfl⟩ ⟨y*y, rfl⟩ <;> decide

end K1810.Example
