import K914.ChartFinite
import K914.Family

/-! Finite exact covers by matched lifts. -/

set_option autoImplicit false

namespace K914.PairChart

variable {G : Type*} [Group G] {A B : Subgroup G}
  {R : Type*} [NonUnitalCommRing R]

private theorem adj_range (f : R → G) (adj : ∀ x y, f (x + y + x*y) = f x * f y)
    (E : NonUnitalSubring R) (hf : Finite E) (ht : ∀ z ∈ E, IsOfFinOrder (f z)) :
    ∃ X : Subgroup G, Finite X ∧ ∀ u, u ∈ X ↔ ∃ z ∈ E, f z = u := by
  let s : Set G := f '' (E : Set R)
  have hzero : f 0 = 1 := by
    have he := adj 0 0
    simp only [zero_add, zero_mul] at he
    exact mul_left_cancel ((mul_one (f 0)).trans he).symm
  have h1 : 1 ∈ s := ⟨0,E.zero_mem,hzero⟩
  have sm {u v : G} (hu : u ∈ s) (hv : v ∈ s) : u * v ∈ s := by
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    exact ⟨_, E.add_mem (E.add_mem hx hy) (E.mul_mem hx hy), adj x y⟩
  have sp {u : G} (hu : u ∈ s) (n : ℕ) : u ^ n ∈ s := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ]; exact sm ih hu
  have si {u : G} (hu : u ∈ s) : u⁻¹ ∈ s := by
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨n,hn,he⟩ := (ht x hx).exists_pow_eq_one
    cases n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ n =>
      rw [pow_succ] at he
      have hpow : f x ^ n = (f x)⁻¹ := eq_inv_of_mul_eq_one_left he
      rw [← hpow]
      exact sp (u := f x) ⟨x,hx,rfl⟩ n
  let X : Subgroup G :=
    { carrier := s, one_mem' := h1, mul_mem' := sm, inv_mem' := si }
  have hs : s.Finite := (Set.finite_coe_iff.mp hf).image f
  exact ⟨X, Set.finite_coe_iff.mpr hs, fun _ => Iff.rfl⟩

variable (C : PairChart A B R)

/-- The swap stays in the two matched families by the formula
b(y) a(x) = a(w) b(w)⁻¹ b(y) b(x), where w=x+y*x. -/
theorem matched_identity (x y : R) :
    (C.b y : G) * (C.a x : G) =
      (C.a (x + y*x) : G) *
        ((C.b (x + y*x) : G)⁻¹ * (C.b y : G) * (C.b x : G)) := by
  have he := C.right_conj (C.b y) x
  rw [C.right_lift, C.lift, C.lift] at he
  calc
    _ = ((C.b y : G) * ((C.a x : G) * (C.b x : G)⁻¹) * (C.b y : G)⁻¹) *
          (C.b y : G) * (C.b x : G) := by group
    _ = _ := by rw [← he]; group

theorem matched_cover {p : ℕ} (D : NonUnitalSubring R)
    (hd : ∀ z ∈ D, IsOfFinAddOrder z)
    (ha : ∀ z ∈ D, PiElem {p} (C.a z : G))
    (hb : ∀ z ∈ D, PiElem {p} (C.b z : G))
    {x y : R} (hx : x ∈ D) (hy : y ∈ D) :
    ∃ X Y : Subgroup G, X ≤ A ∧ Y ≤ B ∧ Finite X ∧ Finite Y ∧ Swap X Y ∧
      (C.a x : G) ∈ X ∧ (C.b y : G) ∈ Y ∧
      (∀ u ∈ X, PiElem {p} u ∧ ∃ z ∈ D, (C.a z : G) = u) ∧
      (∀ v ∈ Y, PiElem {p} v ∧ ∃ z ∈ D, (C.b z : G) = v) := by
  obtain ⟨E,hED,hf,hx',hy'⟩ := C.finite_subring D hd (fun z hz => (ha _ hz).1) hx hy
  obtain ⟨X,hX,ex⟩ := adj_range (fun z => (C.a z : G))
    (fun z w => congrArg Subtype.val (C.a_adj z w)) E hf (fun z hz => (ha _ (hED hz)).1)
  obtain ⟨Y,hY,ey⟩ := adj_range (fun z => (C.b z : G))
    (fun z w => congrArg Subtype.val (C.b_adj z w)) E hf (fun z hz => (hb _ (hED hz)).1)
  have ax (z : R) (hz : z ∈ E) : (C.a z : G) ∈ X := (ex _).mpr ⟨z,hz,rfl⟩
  have by' (z : R) (hz : z ∈ E) : (C.b z : G) ∈ Y := (ey _).mpr ⟨z,hz,rfl⟩
  refine ⟨X,Y,?_,?_,hX,hY,?_,ax x hx',by' y hy',?_,?_⟩
  · intro u hu
    obtain ⟨z,_,rfl⟩ := (ex _).mp hu
    exact (C.a z).property
  · intro v hv
    obtain ⟨z,_,rfl⟩ := (ey _).mp hv
    exact (C.b z).property
  · intro v hv u hu
    obtain ⟨s,hs,rfl⟩ := (ex _).mp hu
    obtain ⟨t,ht,rfl⟩ := (ey _).mp hv
    have hw := E.add_mem hs (E.mul_mem ht hs)
    exact ⟨_,ax _ hw,_,Y.mul_mem (Y.mul_mem (Y.inv_mem (by' _ hw)) (by' t ht)) (by' s hs),
      C.matched_identity s t⟩
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := (ex _).mp hu
    exact ⟨ha _ (hED hz),z,hED hz,rfl⟩
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := (ey _).mp hv
    exact ⟨hb _ (hED hz),z,hED hz,rfl⟩

end K914.PairChart

