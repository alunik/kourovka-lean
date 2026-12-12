import K1252.FiberTerms

/-!
A rooted spanning tree of a labelled orbit graph and its based change of coordinates.
The tree is recorded by its paths from the root. Reachability is expressed by a
connectedness eliminator, which also allows infinite graphs.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {D : Type} [LinearOrder D] {ι κ G : Type}

/-- The endpoint of a positive edge. -/
def dst (X : ι → Perm D) (e : D × ι) := act e.1 (X e.2)

/-- A rooted tree recorded by a choice of word paths from p. -/
structure Tree (X : ι → Perm D) (p : D) where
  rep : D → FreeGroup ι
  root : rep p = 1
  reaches : ∀ v, act p (FreeGroup.lift X (rep v)) = v
  connected : ∀ P : D → Prop, P p →
    (∀ e : D × ι, rep e.1 * FreeGroup.of e.2 = rep (dst X e) →
      (P e.1 ↔ P (dst X e))) → ∀ v, P v

def baseHom [Group G] : Wreath D G →* Perm D where
  toFun := Wreath.base
  map_mul' _ _ := rfl
  map_one' := rfl

theorem base_word [Group G] (X : ι → Perm D) (a : D × ι → G) (w : FreeGroup ι) :
    (FreeGroup.lift (lift X a) w).base = FreeGroup.lift X w := by
  have h : baseHom.comp (FreeGroup.lift (lift X a)) = FreeGroup.lift X := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h w

namespace Tree
variable {X : ι → Perm D} {p : D} (R : Tree X p)

def OnTree (e : D × ι) : Prop := R.rep e.1 * FreeGroup.of e.2 = R.rep (dst X e)
abbrev Basis := {e : D × ι // ¬R.OnTree e}

open Classical in
def extend [One G] (A : R.Basis → G) (e : D × ι) : G :=
  if h : R.OnTree e then 1 else A ⟨e,h⟩

@[simp] theorem extend_on [One G] (A : R.Basis → G) {e : D × ι} (he : R.OnTree e) :
    R.extend A e = 1 := by
  simp [extend, he]

@[simp] theorem extend_off [One G] (A : R.Basis → G) (e : R.Basis) :
    R.extend A e.val = A e := by
  simp [extend, e.property]

variable [Group G]

/-- Product along the unique tree path from the fixed root. -/
def transport (a : D × ι → G) (v : D) :=
  (FreeGroup.lift (lift X a) (R.rep v)).label p

@[simp] theorem transport_root (a : D × ι → G) : R.transport a p = 1 := by
  simp [transport, R.root]

theorem transport_edge (a : D × ι → G) {e : D × ι} (he : R.OnTree e) :
    R.transport a (dst X e) = R.transport a e.1 * a e := by
  unfold transport
  change R.rep e.1 * FreeGroup.of e.2 = R.rep (dst X e) at he
  rw [← he, map_mul, FreeGroup.lift_apply_of,
    Wreath.label_mul, base_word, R.reaches]
  rfl

@[simp] theorem transport_extend (A : R.Basis → G) (v : D) : R.transport (R.extend A) v = 1 := by
  refine R.connected (fun w => R.transport (R.extend A) w = 1) (R.transport_root _) ?_ v
  intro e he
  rw [R.transport_edge _ (e := e) he, R.extend_on _ (e := e) he, mul_one]

theorem transport_gauge (a : D × ι → G) {c : D → G} (hc : c p = 1) (v : D) :
    R.transport (gauge X c a) v = R.transport a v * c v := by
  refine R.connected (fun w => R.transport (gauge X c a) w = R.transport a w * c w)
    (by simp [hc]) ?_ v
  intro e he
  rw [R.transport_edge _ (e := e) he, R.transport_edge a (e := e) he]
  constructor
  · intro hh
    rw [hh]
    simp [gauge, dst, mul_assoc]
  · intro hh
    refine mul_right_cancel (show _ * gauge X c a e = _ * gauge X c a e from ?_)
    rw [hh]
    simp [gauge, dst, mul_assoc]

/-- Labels on the based loops specified by non-tree edges. -/
def hol (a : D × ι → G) (e : R.Basis) :=
  R.transport a e.val.1 * a e.val * (R.transport a (dst X e.val))⁻¹

@[simp] theorem hol_extend (A : R.Basis → G) : R.hol (R.extend A) = A := by
  funext e
  simp [hol]

theorem hol_gauge (a : D × ι → G) {c : D → G} (hc : c p = 1) :
    R.hol (gauge X c a) = R.hol a := by
  funext e
  unfold hol
  rw [R.transport_gauge _ hc, R.transport_gauge _ hc]
  simp only [gauge, dst]
  group

theorem normalize (a : D × ι → G) :
    R.extend (R.hol a) = gauge X (fun v => (R.transport a v)⁻¹) a := by
  funext e
  by_cases he : R.OnTree e
  · rw [R.extend_on _ he]
    change 1 = ((R.transport a e.1)⁻¹)⁻¹ * a e * (R.transport a (dst X e))⁻¹
    rw [R.transport_edge a he, inv_inv, mul_inv_cancel]
  · simp [extend, he, hol, gauge, dst]

theorem hol_eq_iff (a b : D × ι → G) :
    R.hol a = R.hol b ↔ ∃ c : D → G, c p = 1 ∧ b = gauge X c a := by
  constructor
  · intro h
    refine ⟨fun v => (R.transport a v)⁻¹ * R.transport b v, by simp, ?_⟩
    rw [← gauge_mul, ← R.normalize, h, R.normalize, gauge_mul]
    simpa using (gauge_one X b).symm
  · rintro ⟨c, hc, rfl⟩
    exact (R.hol_gauge a hc).symm

include R in
theorem gauge_free (a : D × ι → G) {c : D → G} (hc : c p = 1)
    (h : gauge X c a = a) : c = fun _ => 1 := by
  funext v
  have hh := R.transport_gauge a hc v
  rw [h] at hh
  exact mul_left_cancel ((hh.symm).trans (mul_one _).symm)

end Tree
end K1252.Fiber
