import K49.Transport
import K49.Shear

noncomputable section
namespace K49.Transport

variable {G : Type} [Group G] {k : ℕ} {d : Data G k}
variable (t : Transport d)
variable {a b : MulAut G} {x y : G}

theorem n_mul (ha : t.N a) (hb : t.N b) : t.N (a*b) := by
  unfold N
  rw [t.lin_mul,t.neg_mul,ha.1,hb.1,ha.2,hb.2]
  exact ⟨one_mul _,rfl⟩
theorem n_inner (hx : d.N x) : t.N (MulAut.conj x) := by
  unfold N
  rw [t.lin_inner, t.neg_inner]
  exact (d.n_iff _).mp hx

def realizes (d : Data G k) (a : MulAut G) (x : G) :=
  d.N x ∧ ∀ y, d.N y → a y = x*y*x⁻¹

theorem exists_lift (ha : t.N a) : ∃ x, realizes d a x := by
  obtain ⟨h,f⟩ := (t.n_iff a).mp ha
  exact d.shear a (fun x hx => ⟨t.mapN a hx,h x hx⟩) f (t.diff ha)

open Classical in
def lift (a : MulAut G) : G := if ha : t.N a then (t.exists_lift ha).choose else 1
def v (a : MulAut G) : V := d.v (t.lift a)

theorem spec (ha : t.N a) : realizes d a (t.lift a) := by
  rw [lift, dite_eq_left ha]
  exact (t.exists_lift ha).choose_spec

theorem v_eq (ha : t.N a) (hx : realizes d a x) : t.v a = d.v x := by
  obtain ⟨hy,he⟩ := t.spec ha
  have hc : d.C (x⁻¹ * t.lift a) := by
    apply d.c_of_commutes (d.n_mul (d.n_inv hx.1) hy)
    intro z hz
    have h := (he z hz).symm.trans (hx.2 z hz)
    calc
      _ = x⁻¹ * (t.lift a * z * (t.lift a)⁻¹) * t.lift a := by group
      _ = _ := by rw [h]; group
  have hh := d.cv hc
  rw [d.v_mul (d.n_inv hx.1) hy,d.v_inv hx.1] at hh
  exact (neg_add_eq_zero.mp hh).symm

theorem v_mul (ha : t.N a) (hb : t.N b) : t.v (a*b) = t.v a + t.v b := by
  obtain ⟨hx,fx⟩ := t.spec ha
  obtain ⟨hy,fy⟩ := t.spec hb
  refine (t.v_eq (t.n_mul ha hb) (x := t.lift a * t.lift b) ⟨d.n_mul hx hy,?_⟩).trans
    (d.v_mul hx hy)
  intro z hz
  change a (b z) = _
  rw [fx _ (t.mapN b hz),fy z hz]
  group

theorem v_onto (u : V) : ∃ a, t.N a ∧ t.v a = u := by
  obtain ⟨x,hx,h⟩ := d.v_onto u
  exact ⟨MulAut.conj x, t.n_inner hx,
    (t.v_eq (t.n_inner hx) (x := x) ⟨hx,fun _ _ => rfl⟩).trans h⟩

theorem n_conj (b : MulAut G) (ha : t.N a) : t.N (b*a*b⁻¹) := by
  refine (t.n_iff _).mpr ⟨?_,?_⟩
  · intro y hy
    change d.v (b (a (b⁻¹ y))) = d.v y
    rw [t.plane b _ (t.mapN a (t.mapN b⁻¹ hy)), ((t.n_iff _).mp ha).1 _ (t.mapN b⁻¹ hy),
      ← t.plane b _ (t.mapN b⁻¹ hy)]
    exact congrArg d.v (b.apply_symm_apply y)
  · intro y hy
    change b (a (b⁻¹ y)) = y
    rw [((t.n_iff _).mp ha).2 _ (t.mapC b⁻¹ hy)]
    exact b.apply_symm_apply y

theorem v_conj (b : MulAut G) (ha : t.N a) : t.v (b*a*b⁻¹) = t.lin b (t.v a) := by
  obtain ⟨hx,fx⟩ := t.spec ha
  refine (t.v_eq (t.n_conj b ha) (x := b (t.lift a)) ⟨t.mapN b hx,?_⟩).trans (t.plane b _ hx)
  intro y hy
  change b (a (b⁻¹ y)) = _
  rw [fx _ (t.mapN b⁻¹ hy),map_mul,map_mul,map_inv,show b (b⁻¹ y) = y from b.apply_symm_apply y]

theorem c_iff (a : MulAut G) : FixedN d a ↔ t.N a ∧ t.v a = 0 := by
  constructor
  · intro ha
    have hn := t.fixedN_mem ha
    refine ⟨hn,(t.v_eq hn (x := 1) ⟨d.n_one,fun x hx => ?_⟩).trans d.v_one⟩
    simpa using ha x hx
  · rintro ⟨hn,hv⟩
    obtain ⟨hx,he⟩ := t.spec hn
    have hc := (d.c_iff _).mpr ⟨hx,hv⟩
    intro x h
    rw [he x h,← d.central h hc,mul_inv_cancel_right]

include t in
theorem fixed_comm (ha : FixedN d a) (hb : FixedN d b) : a*b = b*a := by
  ext g
  change a (b g) = b (a g)
  let x := a g * g⁻¹
  let y := b g * g⁻¹
  have hx : d.C x := t.fixedN_diff ha g
  have hy : d.C y := t.fixedN_diff hb g
  have ax : a g = x * g := by simp [x]
  have by' : b g = y * g := by simp [y]
  calc
    _ = y * (x*g) := by rw [by',map_mul,ha _ (d.cn hy),ax]
    _ = x * (y*g) := by rw [← mul_assoc,d.central (d.cn hy) hx,mul_assoc]
    _ = _ := by rw [ax,map_mul,hb _ (d.cn hx),by']

theorem inner_fixed (ha : t.N a) : FixedN d ((MulAut.conj (t.lift a))⁻¹ * a) := by
  intro y hy
  change (MulAut.conj (t.lift a))⁻¹ (a y) = _
  rw [(t.spec ha).2 y hy]
  exact (MulAut.conj (t.lift a)).symm_apply_apply _

theorem comm_eq (ha : t.N a) (hb : t.N b) :
    a*b*a⁻¹*b⁻¹ = MulAut.conj (t.lift a*t.lift b*(t.lift a)⁻¹*(t.lift b)⁻¹) := by
  let x := MulAut.conj (t.lift a)
  let y := MulAut.conj (t.lift b)
  let u := x⁻¹ * a
  let v' := y⁻¹ * b
  have hu : FixedN d u := t.inner_fixed ha
  have hv : FixedN d v' := t.inner_fixed hb
  have hxy {z : MulAut G} (hz : FixedN d z) (g : G) (hg : d.N g) :
      z * MulAut.conj g = MulAut.conj g * z := by
    ext w
    change z (g*w*g⁻¹) = g*z w*g⁻¹
    rw [map_mul,map_mul,map_inv,hz _ hg]
  have h1 : u*y = y*u := hxy hu _ (t.spec hb).1
  have h2 : v'*x = x*v' := hxy hv _ (t.spec ha).1
  have h3 := t.fixed_comm hu hv
  have ea : a = x*u := by simp [u]
  have eb : b = y*v' := by simp [v']
  simp only [map_mul,map_inv]
  change _ = x*y*x⁻¹*y⁻¹
  calc
    _ = (x*y)*(u*v')*((y*x)*(u*v'))⁻¹ := by
      conv_lhs => rw [mul_assoc (a*b), ← mul_inv_rev,ea,eb]
      have aux : x*u*(y*v') = x*y*(u*v') := by rw [← mul_assoc,mul_assoc x u y,h1]; group
      have aux' : y*v'*(x*u) = y*x*(u*v') := by rw [← mul_assoc,mul_assoc y v' x,h2,h3]; group
      rw [aux,aux']
    _ = _ := by group
end K49.Transport
