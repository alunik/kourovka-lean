import Embedding.Array
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Logic.Function.Iterate

/-! The two-generator construction in the unrestricted wreath product. -/
set_option autoImplicit false
namespace Embedding1873

open SemidirectProduct
open scoped commutatorElement

universe u
abbrev Grid := ℤ × ℤ
abbrev Shifts := Multiplicative Grid
abbrev Arr := Grid → ℤ

variable {G : Type u} [Group G]

/-- Both generators of the top group act by forward translation. -/
def translation (G : Type u) [Group G] : Shifts →* MulAut (Grid → G) where
  toFun s :=
    { toFun := fun b p => b (p + s.toAdd)
      invFun := fun b p => b (p - s.toAdd)
      left_inv := by intro b; funext p; simp
      right_inv := by intro b; funext p; simp
      map_mul' := by intros; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro b
    funext p
    change b (p + 0) = b p
    rw [add_zero]
  map_mul' := by
    intro a b
    apply MulEquiv.ext
    intro v
    funext p
    change v (p + (a.toAdd + b.toAdd)) = v (p + a.toAdd + b.toAdd)
    rw [add_assoc]

abbrev W (G : Type u) [Group G] := SemidirectProduct (Grid → G) Shifts (translation G)

def horizontal (G : Type u) [Group G] (n : ℕ) : W G :=
  inr (Multiplicative.ofAdd ((n : ℤ), (0 : ℤ)) : Shifts)

def vertical (G : Type u) [Group G] : W G :=
  inr (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) : Shifts)

theorem horizontal_mem {H : Subgroup (W G)} (hx : horizontal G 1 ∈ H) (n : ℕ) :
    horizontal G n ∈ H := by
  induction n with
  | zero =>
    have hz : horizontal G 0 = 1 := by
      unfold horizontal
      exact map_one _
    rw [hz]
    exact H.one_mem
  | succ n ih =>
    have hs : horizontal G (n+1) = horizontal G n * horizontal G 1 := by
      unfold horizontal
      rw [← map_mul]
      congr 1
    rw [hs]
    exact H.mul_mem ih hx

/-- One cyclic subgroup at each coordinate. -/
def lamps (m : ℕ) (g : ℕ → G) (v : Arr) : Grid → G :=
  fun p => g (p.1 % (m : ℤ)).toNat ^ v p

def encoded (m : ℕ) (g : ℕ → G) (v : Arr) : W G := inl (lamps m g v)

theorem enc_comm (m : ℕ) (g : ℕ → G) (v w : Arr) :
    Commute (encoded m g v) (encoded m g w) := by
  unfold encoded
  apply Commute.map
  change lamps m g v * lamps m g w = lamps m g w * lamps m g v
  funext p
  simp only [Pi.mul_apply, lamps, ← zpow_add, add_comm (v p)]

theorem x_conj (i : ℕ) (b : Grid → G) :
    horizontal G i * inl b * (horizontal G i)⁻¹ =
    (inl (fun p : Grid => b (p.1 + (i : ℤ), p.2)) : W G) := by
  unfold horizontal
  rw [← map_inv, ← inl_aut]
  congr 1
  funext p
  change b (p.1 + (i : ℤ), p.2 + 0) = _
  rw [add_zero]

theorem y_conj (b : Grid → G) :
    vertical G * inl b * (vertical G)⁻¹ =
    (inl (fun p : Grid => b (p.1, p.2 + 1)) : W G) := by
  unfold vertical
  rw [← map_inv, ← inl_aut]
  congr 1
  funext p
  change b (p.1 + 0, p.2 + 1) = _
  rw [add_zero]


theorem x_diff (m : ℕ) (g : ℕ → G) (v : Arr) :
    ⁅horizontal G m, encoded m g v⁆ = encoded m g (dx m v) := by
  unfold encoded
  rw [commutatorElement_def, x_conj, ← map_inv, ← map_mul]
  congr 1
  funext p
  have he : (p.1 + (m : ℤ)) % (m : ℤ) = p.1 % (m : ℤ) := by
    exact Int.add_emod_right p.1 m
  simp only [Pi.mul_apply, Pi.inv_apply, lamps, dx, he, zpow_sub]

theorem y_diff (m : ℕ) (g : ℕ → G) (v : Arr) :
    ⁅vertical G, encoded m g v⁆ = encoded m g (dy v) := by
  unfold encoded
  rw [commutatorElement_def, y_conj, ← map_inv, ← map_mul]
  congr 1
  funext p
  simp only [Pi.mul_apply, Pi.inv_apply, lamps, dy, zpow_sub]

def twist (m : ℕ) (g : ℕ → G) (u : Arr) : W G := encoded m g u * vertical G

theorem start_diff (m : ℕ) (g : ℕ → G) (u : Arr) :
    ⁅horizontal G m, twist m g u⁆ = encoded m g (dx m u) := by
  have h : Commute (horizontal G m) (vertical G) :=
    (Commute.all _ _).map (inr : Shifts →* W G)
  rw [twist, commutatorElement_mul_right_eq_mul_conj, h.commutator_eq, x_diff]
  simp

theorem twist_diff (m : ℕ) (g : ℕ → G) (u v : Arr) :
    ⁅twist m g u, encoded m g v⁆ = encoded m g (dy v) := by
  rw [twist, commutatorElement_mul_left_eq_conj_mul, y_diff,
    (enc_comm m g u v).commutator_eq, (enc_comm m g u (dy v)).eq]
  simp


/-- Repeated commutators implement all mixed differences with positive horizontal order. -/
theorem mixed_mem (m : ℕ) (g : ℕ → G) (u : Arr) {H : Subgroup (W G)}
    (hx : horizontal G 1 ∈ H) (ht : twist m g u ∈ H) (i j : ℕ) :
    encoded m g ((dy^[j]) ((dx m)^[i+1] u)) ∈ ⁅H,H⁆ := by
  have hm := horizontal_mem hx m
  have step (n : ℕ) : encoded m g ((dx m)^[n+1] u) ∈ ⁅H,H⁆ := by
    induction n with
    | zero =>
      rw [Function.iterate_one, ← start_diff]
      exact Subgroup.commutator_mem_commutator hm ht
    | succ n ih =>
      rw [Function.iterate_succ_apply' (dx m) (n+1), ← x_diff]
      exact Subgroup.commutator_mem_commutator hm (H.commutator_le_self ih)
  induction j with
  | zero => exact step i
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← twist_diff m g u]
    exact Subgroup.commutator_mem_commutator ht (H.commutator_le_self ih)

/-- Place the same element on every column with residue zero. -/
def stripe (m : ℕ) (G : Type u) [Group G] : G →* (Grid → G) where
  toFun z p := if p.1 % (m : ℤ) = 0 then z else 1
  map_one' := by funext p; simp
  map_mul' := by intro z w; funext p; simp only [Pi.mul_apply]; split <;> simp

def copy (m : ℕ) (G : Type u) [Group G] : G →* W G := inl.comp (stripe m G)

theorem copy_inj (m : ℕ) : Function.Injective (copy m G) := by
  intro x y h
  have hh : stripe m G x = stripe m G y := inl_injective (φ := translation G) h
  simpa [stripe] using congrFun hh (0,0)

theorem translate_residue (m i : ℕ) (hi : i < m) (x : ℤ) :
    (x + (i : ℤ)) % (m : ℤ) = (i : ℤ) ↔ x % (m : ℤ) = 0 := by
  have h : (i : ℤ) % (m : ℤ) = (i : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hi)
  constructor
  · intro he
    have ht := Int.sub_emod (x + (i : ℤ)) i m
    rw [add_sub_cancel_right, he, h, sub_self, Int.zero_emod] at ht
    exact ht
  · intro he
    rw [Int.add_emod, he, zero_add, h, h]

theorem align (m i : ℕ) (hi : i < m) (g : ℕ → G) (v : Arr)
    (hv : ∀ p : Grid, v p = if p.1 % (m : ℤ) = (i : ℤ) then 1 else 0) :
    horizontal G i * encoded m g v * (horizontal G i)⁻¹ = copy m G (g i) := by
  unfold encoded copy
  rw [x_conj, MonoidHom.comp_apply]
  apply congrArg (inl : (Grid → G) →* W G)
  funext p
  by_cases h : p.1 % (m : ℤ) = 0
  · have he := (translate_residue m i hi p.1).mpr h
    simp [lamps, hv, he, stripe, h]
  · have he := mt (translate_residue m i hi p.1).mp h
    simp [lamps, hv, he, stripe, h]

theorem conj_in_derived {D : Type*} [Group D] {H : Subgroup D}
    {a b : D} (ha : a ∈ H) (hb : b ∈ ⁅H,H⁆) : a * b * a⁻¹ ∈ ⁅H,H⁆ := by
  have h := Subgroup.commutator_mem_commutator ha (H.commutator_le_self hb)
  simpa only [commutatorElement_def, inv_mul_cancel_right] using
    (⁅H,H⁆ : Subgroup D).mul_mem h hb

theorem indexed_generators (G : Type*) [Group G] [Group.FG G] :
    ∃ m : ℕ, 0 < m ∧ ∃ g : ℕ → G,
      ∀ K : Subgroup G, (∀ i : ℕ, i < m → g i ∈ K) → ∀ x : G, x ∈ K := by
  classical
  obtain ⟨s,hs,hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let _ := hfin.fintype
  let e := Fintype.equivFin s
  let g : ℕ → G := fun i => if hi : i < Fintype.card s then (e.symm ⟨i, hi⟩).1 else 1
  refine ⟨Fintype.card s + 1, Nat.succ_pos _, g, ?_⟩
  intro K hk x
  suffices h : Subgroup.closure s ≤ K from h (by rw [hs]; trivial)
  apply (Subgroup.closure_le K).mpr
  intro y hy
  let i := e ⟨y, hy⟩
  have he : g i = y := by
    dsimp only [g]
    rw [dite_eq_left i.isLt]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)
  rw [← he]
  exact hk _ (Nat.lt_succ_of_lt i.isLt)

theorem generators_of_closure {H : Subgroup G} (a b : G)
    (h : Subgroup.closure ({a,b} : Set G) = H) :
    ∃ x y : H, Subgroup.closure ({x, y} : Set H) = ⊤ := by
  let x : H := ⟨a, by rw [← h]; exact Subgroup.subset_closure (by simp)⟩
  let y : H := ⟨b, by rw [← h]; exact Subgroup.subset_closure (by simp)⟩
  refine ⟨x,y,?_⟩
  rw [← Subgroup.map_subtype_inj, MonoidHom.map_closure, Subgroup.map_top, H.range_subtype]
  simpa only [Set.image_insert_eq, Set.image_singleton, Subgroup.subtype_apply, x, y] using h

theorem restrict_embedding {H : Subgroup G} {D : Type*} [Group D]
    (d : D →* G) (hd : Function.Injective d) (hk : ∀ z, d z ∈ ⁅H,H⁆) :
    ∃ e : D →* H, Function.Injective e ∧ e.range ≤ commutator H := by
  let e := d.codRestrict H (fun z => H.commutator_le_self (hk z))
  refine ⟨e, fun x y he => hd (congrArg Subtype.val he), ?_⟩
  rintro _ ⟨z,rfl⟩
  apply (Subgroup.mem_map_iff_mem H.subtype_injective).mp
  rw [H.map_subtype_commutator]
  exact hk z

theorem project_derived {N Q : Type*} [Group N] [CommGroup Q] {φ : Q →* MulAut N}
    (H : Subgroup (SemidirectProduct N Q φ)) :
    ∃ f : commutator H →* N, Function.Injective f := by
  have hker : ⁅H,H⁆ ≤ (rightHom : SemidirectProduct N Q φ →* Q).ker := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact (Commute.all _ _).commutator_eq
  have hr (z : commutator H) : ((z.val : H).val).right = 1 := by
    apply hker
    rw [← H.map_subtype_commutator]
    exact ⟨z.val,z.property,rfl⟩
  let f : commutator H →* N := {
    toFun := fun z => z.val.val.left
    map_one' := rfl
    map_mul' := by
      intro z w
      change (z.val.val * w.val.val).left = z.val.val.left * w.val.val.left
      rw [mul_left, hr, map_one]
      rfl }
  refine ⟨f,?_⟩
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact SemidirectProduct.ext hxy ((hr x).trans (hr y).symm)

/-- The construction works for any finitely generated group, even if it is not solvable. -/
theorem two_generator_copy (G : Type u) [Group G] [Group.FG G] :
    ∃ H : Subgroup (W G),
      (∃ x y : H, Subgroup.closure ({x,y} : Set H) = ⊤) ∧
      (∃ e : G →* H, Function.Injective e ∧ e.range ≤ commutator H) := by
  obtain ⟨m,hm,g,hg⟩ := indexed_generators G
  obtain ⟨u, hu⟩ := arrays m hm
  let H := Subgroup.closure ({horizontal G 1, twist m g u} : Set (W G))
  have hx : horizontal G 1 ∈ H := Subgroup.subset_closure (by simp)
  have ht : twist m g u ∈ H := Subgroup.subset_closure (by simp)
  refine ⟨H, generators_of_closure _ _ rfl, restrict_embedding (copy m G) (copy_inj m) ?_⟩
  have hK := hg ((⁅H,H⁆ : Subgroup (W G)).comap (copy m G))
  apply hK
  intro i hi
  change copy m G (g i) ∈ ⁅H,H⁆
  rw [← align m i hi g _ (hu i hi)]
  exact conj_in_derived (horizontal_mem hx i) (mixed_mem m g u hx ht i (m-1-i))

end Embedding1873
