import K516.MachineArithCode

/-!
Each active state contributes one source progression for each residue of
the register code modulo the instruction's prime. This uniform refinement
also covers jumps and increments. Two successive remainder calculations
distinguish every source on all of ℤ.
-/

noncomputable section
namespace K516.Counter.Arith

open scoped Classical

private theorem separate {n : ℕ} {i j : Fin n} {a b : ℤ}
    (h : (i.val : ℤ) + n * a = (j.val : ℤ) + n * b) : i = j ∧ a = b := by
  have same := congrArg (fun z : ℤ => z % n) h
  simp only [Int.add_mul_emod_self_left, ← Int.natCast_emod,
    Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at same
  have h' : i = j := Fin.ext (Int.ofNat_injective same)
  subst j
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  exact ⟨rfl, mul_left_cancel₀ hn (add_left_cancel h)⟩

variable (P : HardProgram) [Fintype P.Q]

def label : P.Q ≃ Fin (Fintype.card P.Q) := Fintype.equivFin _

theorem card_pos : 0 < Fintype.card P.Q := Fintype.card_pos_iff.mpr ⟨P.z⟩

def box (q : P.Q) (v : ℤ) : ℤ := ((label P q).val : ℤ) + Fintype.card P.Q * v

theorem label_eq {q j : P.Q} {a b : ℤ} (h : box P q a = box P j b) : q = j :=
  (label P).injective (separate (i := label P q) (j := label P j) h).1

def encode (x : P.Q × Mem) : ℤ := box P x.1 (data P x.2)

abbrev Idx := Σ q : {q : P.Q // P.p q ≠ .halt}, Fin (modulus (P.p q.val))

def raw (i : Idx P) : ProgRule :=
  let a := i.1.val
  let d := branch a (P.p a) i.2.val
  { α := box P a i.2.val
    p := ↑(Fintype.card P.Q * modulus (P.p a))
    β := box P d.1 d.2.1
    q := ↑(Fintype.card P.Q * d.2.2)
    p_pos := by exact_mod_cast Nat.mul_pos (card_pos P) (mod_pos _)
    q_pos := by exact_mod_cast Nat.mul_pos (card_pos P) (branch_pos _ _ _) }

theorem raw_src (i : Idx P) (k : ℤ) :
    (raw P i).src k = box P i.1.val (i.2.val + modulus (P.p i.1.val) * k) := by
  simp only [raw, ProgRule.src, box, Nat.cast_mul]
  ring

theorem raw_dst (i : Idx P) (k : ℤ) :
    (raw P i).dst k =
      let d := branch i.1.val (P.p i.1.val) i.2.val
      box P d.1 (d.2.1 + d.2.2 * k) := by
  simp only [raw, ProgRule.dst, box, Nat.cast_mul]
  ring

theorem raw_unique (i j : Idx P) (k l : ℤ)
    (h : (raw P i).src k = (raw P j).src l) : i = j ∧ k = l := by
  rw [raw_src, raw_src] at h
  have s := separate (i := label P i.1.val) (j := label P j.1.val) h
  have e : i.1 = j.1 := Subtype.ext ((label P).injective s.1)
  rcases i with ⟨u, a⟩
  rcases j with ⟨v, b⟩
  change u = v at e
  subst v
  obtain ⟨rfl, rfl⟩ := separate (i := a) (j := b) s.2
  exact ⟨rfl, rfl⟩

def number : Idx P ≃ Fin (Fintype.card (Idx P)) := Fintype.equivFin _

def rules (i : Fin (Fintype.card (Idx P))) : ProgRule := raw P ((number P).symm i)

theorem unique (i j : Fin (Fintype.card (Idx P))) (k l : ℤ)
    (h : (rules P i).src k = (rules P j).src l) : i = j ∧ k = l :=
  let e := raw_unique P ((number P).symm i) ((number P).symm j) k l h
  ⟨(number P).symm.injective e.1, e.2⟩

theorem deterministic {x y z : ℤ} (hy : progStep (rules P) x y)
    (hz : progStep (rules P) x z) : y = z := by
  obtain ⟨i, k, hx, rfl⟩ := hy
  obtain ⟨j, l, hx', rfl⟩ := hz
  obtain ⟨rfl, rfl⟩ := unique P i j k l (hx.symm.trans hx')
  rfl

theorem terminal {q : P.Q} (h : P.p q = .halt) (v : ℤ)
    (i : Fin (Fintype.card (Idx P))) (k : ℤ) : (rules P i).src k ≠ box P q v := by
  intro he
  rw [rules, raw_src] at he
  exact ((number P).symm i).1.property ((congrArg P.p (label_eq P he)).trans h)

omit [Fintype P.Q] in
private theorem live {s : Mem} {q : P.Q} {y : P.Q × Mem}
    (h : step P.p (q, s) y) : P.p q ≠ .halt := by
  change (P.p q).step s y at h
  intro e
  rw [e] at h
  exact h

theorem simulation {x y : P.Q × Mem} (h : step P.p x y) :
    progStep (rules P) (encode P x) (encode P y) := by
  rcases x with ⟨q, s⟩
  have hq := live P h
  let v := data P s
  let m := modulus (P.p q)
  let r := v % m
  let k := v / m
  let i : Idx P := ⟨⟨q, hq⟩, ⟨r, Nat.mod_lt _ (mod_pos _)⟩⟩
  refine ⟨number P i, (k : ℤ), ?_, ?_⟩
  · rw [rules, (number P).symm_apply_apply, raw_src]
    change box P q v = box P q ((r : ℤ) + (m : ℤ) * k)
    rw [← Nat.cast_mul, ← Nat.cast_add, show r + m * k = v from Nat.mod_add_div _ _]
  · rw [rules, (number P).symm_apply_apply, raw_dst]
    let d := branch q (P.p q) r
    have hev : (d.1, d.2.1 + d.2.2 * k) = (y.1, data P y.2) :=
      Option.some.inj ((branch_forward q (P.p q) v hq).trans
        (forward_step P (mem_used P q) h))
    change box P y.1 (data P y.2) =
      box P d.1 ((d.2.1 : ℤ) + (d.2.2 : ℤ) * (k : ℤ))
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact congrArg (fun p : P.Q × ℕ => box P p.1 p.2) hev.symm

theorem reflection {x : P.Q × Mem} {b : ℤ}
    (h : progStep (rules P) (encode P x) b) :
    ∃ y, step P.p x y ∧ b = encode P y := by
  rcases x with ⟨q, s⟩
  have active : P.p q ≠ .halt := by
    intro hz
    obtain ⟨i, k, he, -⟩ := h
    exact terminal P hz (data P s) i k he.symm
  have e : ∃ y, step P.p (q, s) y := by
    change ∃ y, (P.p q).step s y
    cases he : P.p q with
    | halt => exact (active he).elim
    | jump j => exact ⟨_, rfl⟩
    | inc i j => exact ⟨_, rfl⟩
    | dec i z j => exact ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := e
  exact ⟨y, hy, deterministic P h (simulation P hy)⟩

end K516.Counter.Arith

