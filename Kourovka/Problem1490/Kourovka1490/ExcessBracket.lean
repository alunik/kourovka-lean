import Kourovka1489.GradedMod

/-!
The excess bracket uses the same zero-based lower central indices as gamma.
A leading coefficient at a shifted output need not be a coefficient of
the ordinary graded Lie bracket. We project Hall–Witt at that output
directly in the group.
-/

namespace Kourovka1490.Excess

open Kourovka1489 Kourovka1489.Graded
open scoped commutatorElement

variable {G : Type*} [Group G] {p i j m : ℕ} {e : ℕ → G}
  {x y z : G} {a b c : ZMod p}

structure Line (p : ℕ) (e : ℕ → G) (i : ℕ) : Prop where
  single : width G p i = 1
  mem : e i ∈ gamma G i
  out : e i ∉ gamma G (i+1)

def Lead (p : ℕ) (e : ℕ → G) (i : ℕ) (x : G) (a : ZMod p) : Prop :=
  ∃ hx : x ∈ gamma G i, ∃ he : e i ∈ gamma G i,
    reduce G p (symb hx) = a • reduce G p (symb he)

structure ShiftAt (p : ℕ) (e : ℕ → G) (g : G) (k : ℕ) (a : ZMod p) (i : ℕ) : Prop where
  order : ∀ x ∈ gamma G i, ⁅x,g⁆ ∈ gamma G (i+k)
  basis : Lead p e (i+k) ⁅e i,g⁆ a

structure Window (p : ℕ) (e : ℕ → G) (c : ℕ → ℕ → ZMod p) (B M D : ℕ) : Prop where
  lines : ∀ i, B ≤ i → i ≤ M → Line p e i
  order : ∀ i j, B ≤ i → B ≤ j → i+j+D ≤ M →
    ⁅gamma G i,gamma G j⁆ ≤ gamma G (i+j+D)
  coeff : ∀ i j, B ≤ i → B ≤ j → i+j+D ≤ M →
    Lead p e (i+j+D) ⁅e i,e j⁆ (c i j)

theorem Lead.mem (h : Lead p e i x a) : x ∈ gamma G i := h.choose

theorem Lead.gen (h : Lead p e i x a) : e i ∈ gamma G i := h.choose_spec.choose

theorem Lead.index (h : Lead p e i x a) (hij : i = j) : Lead p e j x a := hij ▸ h

theorem Line.one (h : Line p e i) : Lead p e i (e i) 1 :=
  ⟨h.mem, h.mem, (one_smul (ZMod p) _).symm⟩

theorem zero_lead (he : e i ∈ gamma G i) (hx : x ∈ gamma G (i+1)) :
    Lead p e i x 0 := by
  have hx' : x ∈ gamma G i := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i) hx
  exact ⟨hx', he, by rw [(symb_eq_zero hx').mpr hx, map_zero, zero_smul]⟩

theorem Lead.mul (h : Lead p e i x a) (h' : Lead p e i y b) :
    Lead p e i (x*y) (a+b) := by
  obtain ⟨hx,he,ha⟩ := h
  obtain ⟨hy,_,hb⟩ := h'
  refine ⟨(gamma G i).mul_mem hx hy, he, ?_⟩
  rw [symb_mul hx hy, map_add, ha, hb, add_smul]

theorem Lead.inv (h : Lead p e i x a) : Lead p e i x⁻¹ (-a) := by
  obtain ⟨hx,he,ha⟩ := h
  refine ⟨(gamma G i).inv_mem hx, he, ?_⟩
  rw [symb_inv hx, map_neg, ha, neg_smul]

theorem Lead.swap (h : Lead p e i ⁅x,y⁆ a) : Lead p e i ⁅y,x⁆ (-a) := by
  have h' := h.inv
  rwa [commutatorElement_inv] at h'

theorem Lead.conj (h : Lead p e i x a) (g : G) : Lead p e i (g*x*g⁻¹) a := by
  obtain ⟨hx,he,ha⟩ := h
  exact ⟨conj_mem hx g, he, by rw [symb_conj hx g, ha]⟩

theorem Lead.cmul (h : Lead p e i ⁅x,z⁆ a) (h' : Lead p e i ⁅y,z⁆ b) :
    Lead p e i ⁅x*y,z⁆ (a+b) := by
  rw [commutatorElement_mul_left_eq_conj_mul, add_comm]
  exact (h'.conj x).mul h

theorem Lead.cpow (h : Lead p e i ⁅x,z⁆ a) (n : ℕ) :
    Lead p e i ⁅x^n,z⁆ (n • a) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    apply zero_lead h.gen
    simp [commutatorElement_def]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.cmul h

theorem Lead.witt (h : Lead p e m ⁅⁅x,y⁆,z⁆ a)
    (hd : ⁅⁅x,y⁆,⁅y,z⁆⁆ ∈ gamma G (m+1)) :
    Lead p e m ⁅⁅x,y⁆,y*z*y⁻¹⁆ a := by
  have h' := ((zero_lead (p := p) (e := e) h.gen hd).swap.cmul h.swap).swap
  have he : ⁅y,z⁆ * z = y*z*y⁻¹ := by
    rw [commutatorElement_def, inv_mul_cancel_right]
  rwa [he, neg_zero, zero_add, neg_neg] at h'

private theorem red_eq (he : Elementary G p i)
    (hx : x ∈ gamma G i) (hy : y ∈ gamma G i)
    (h : reduce G p (symb hx) = reduce G p (symb hy)) : symb hx = symb hy := by
  have h' : embed G p i (proj hx) = embed G p i (proj hy) := h
  exact congrArg (DirectSum.of (Gr G) i) (embed_injective he h')

private theorem red_zero (he : Elementary G p i) (hx : x ∈ gamma G i)
    (h : reduce G p (symb hx) = 0) : x ∈ gamma G (i+1) := by
  have h' : embed G p i (proj hx) = embed G p i 0 := by
    rw [map_zero]
    exact h
  apply (symb_eq_zero hx).mp
  rw [symb, embed_injective he h', map_zero]

private theorem symb_power (hx : x ∈ gamma G i) (n : ℕ) :
    symb ((gamma G i).pow_mem hx n) = n • symb hx := by
  induction n with
  | zero =>
    rw [zero_smul, symb_eq_zero, pow_zero]
    exact (gamma G _).one_mem
  | succ n ih =>
    calc
      _ = symb ((gamma G i).mul_mem ((gamma G i).pow_mem hx n) hx) :=
        symb_congr _ _ rfl (pow_succ x n)
      _ = _ := by rw [symb_mul ((gamma G i).pow_mem hx n) hx, ih, succ_nsmul]

variable [Fact p.Prime]

theorem Lead.rep (h : Lead p e i x a) (hel : Elementary G p i) :
    (e i ^ a.val)⁻¹ * x ∈ gamma G (i+1) := by
  obtain ⟨hx,he,ha⟩ := h
  apply (symb_eq_iff ((gamma G i).pow_mem he a.val) hx).mp
  apply red_eq hel
  rw [symb_power he, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val, ha]

theorem Lead.scale (h : Lead p e i x a) (he : Elementary G p i)
    (hdeep : ∀ w ∈ gamma G (i+1), ⁅w,y⁆ ∈ gamma G (m+1))
    (hb : Lead p e m ⁅e i,y⁆ b) : Lead p e m ⁅x,y⁆ (a*b) := by
  have hd := hdeep _ (h.rep he)
  have h' := (hb.cpow a.val).cmul (zero_lead (p := p) (e := e) hb.gen hd)
  rw [mul_inv_cancel_left, add_zero, ← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val, smul_eq_mul] at h'
  exact h'

variable [Finite G]

theorem Line.elem (h : Line p e i) (hg : IsPGroup p G) : Elementary G p i :=
  elementary_of_line Fact.out hg h.single

theorem Line.nonzero (h : Line p e i) (hg : IsPGroup p G) :
    reduce G p (symb h.mem) ≠ 0 :=
  fun hz => h.out (red_zero (h.elem hg) h.mem hz)

theorem Line.unique (h : Line p e i) (hg : IsPGroup p G)
    (hx : Lead p e i x a) (hy : Lead p e i x b) : a = b := by
  obtain ⟨_,_,ha⟩ := hx
  obtain ⟨_,_,hb⟩ := hy
  have hd : (a-b) • reduce G p (symb h.mem) = 0 := by
    rw [sub_smul, ← ha, ← hb, sub_self]
  by_contra hab
  apply h.nonzero hg
  have hd' : (a-b)⁻¹ • ((a-b) • reduce G p (symb h.mem)) = 0 := by
    rw [hd, smul_zero]
  rwa [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul] at hd'

theorem Line.exists_lead (h : Line p e i) (hg : IsPGroup p G) (hx : x ∈ gamma G i) :
    ∃ a : ZMod p, Lead p e i x a := by
  have hr := (finrank_eq_width hg (h.elem hg)).trans h.single
  have hx' := reduce_mem_W p hx
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hr (reduce_mem_W p h.mem)
    (h.nonzero hg)] at hx'
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx'
  exact ⟨a,hx,h.mem,ha.symm⟩

theorem Line.deep (h : Line p e i) (hg : IsPGroup p G)
    (hx : Lead p e i x 0) : x ∈ gamma G (i+1) := by
  obtain ⟨hx',_,ha⟩ := hx
  rw [zero_smul] at ha
  exact red_zero (h.elem hg) hx' ha

/-- Project Hall–Witt at any output where the three secondary brackets vanish. -/
theorem Line.jacobi (h : Line p e m) (hg : IsPGroup p G)
    (ha : Lead p e m ⁅⁅x,y⁆,z⁆ a) (hb : Lead p e m ⁅⁅y,z⁆,x⁆ b)
    (hc : Lead p e m ⁅⁅z,x⁆,y⁆ c)
    (hab : ⁅⁅x,y⁆,⁅y,z⁆⁆ ∈ gamma G (m+1))
    (hbc : ⁅⁅y,z⁆,⁅z,x⁆⁆ ∈ gamma G (m+1))
    (hca : ⁅⁅z,x⁆,⁅x,y⁆⁆ ∈ gamma G (m+1)) : a+b+c = 0 := by
  have h' := ((ha.witt hab).mul (hb.witt hbc)).mul (hc.witt hca)
  rw [commutatorElement_commutatorElement_conj_mul] at h'
  exact h.unique hg h' (zero_lead h.mem (gamma G _).one_mem)

end Kourovka1490.Excess
