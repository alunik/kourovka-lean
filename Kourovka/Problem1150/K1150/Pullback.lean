import K1150.Defs

/-! Exactness of Mader's pullbacks and realization of arbitrary extensions when nC = 0. -/
set_option autoImplicit false
noncomputable section

namespace K1150

section Maps
universe u v
variable {A : Type u} {C : Type v} [AddCommGroup A] [AddCommGroup C]

private theorem reduce_multiple (n : ℕ) (a : A) :
    QuotientAddGroup.mk' (multiples n A) (n • a) = 0 :=
  (QuotientAddGroup.eq_zero_iff (n • a)).2 ⟨a, rfl⟩

theorem middle_contains (n : ℕ) (f : C →+ A ⧸ multiples n A) :
    multiples n (A × C) ≤ middle n f := by
  rintro _ ⟨⟨a, c⟩, rfl⟩
  change QuotientAddGroup.mk' (multiples n A) (n • a) = f (n • c)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective (multiples n A) (f c)
  rw [reduce_multiple, map_nsmul, ← hb, ← map_nsmul, reduce_multiple]

end Maps

section Exact
universe u v w z
variable {A : Type u} {C : Type v} {E : Type w} {B : Type z}
  [AddCommGroup A] [AddCommGroup C] [AddCommGroup E] [AddCommGroup B]
  {i : A →+ E} {r : E →+ C}

theorem middle_exact (n : ℕ) (ha : ∀ a : A, n • a = 0 → a = 0)
    (f : C →+ A ⧸ multiples n A) : ShortExact (middleIn n f) (middleOut n f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have h : n • a = n • b :=
      congrArg (fun x : middle n f => x.val.1) hab
    apply sub_eq_zero.mp
    apply ha
    rw [smul_sub, h, sub_self]
  · intro c
    obtain ⟨a, ha'⟩ := QuotientAddGroup.mk'_surjective (multiples n A) (f c)
    exact ⟨⟨(a, c), ha'⟩, rfl⟩
  · intro x
    constructor
    · intro hx
      change x.val.2 = 0 at hx
      have hq : QuotientAddGroup.mk' (multiples n A) x.val.1 = f x.val.2 := x.property
      rw [hx, map_zero] at hq
      have hmem : x.val.1 ∈ multiples n A :=
        (QuotientAddGroup.eq_zero_iff x.val.1).mp hq
      obtain ⟨a, ha'⟩ := hmem
      refine ⟨a, Subtype.ext ?_⟩
      exact Prod.ext ha' hx.symm
    · rintro ⟨a, rfl⟩
      rfl

/-- Lift n times the identity through the left map of the sequence. -/
private theorem lift_multiple (n : ℕ) (hc : ∀ c : C, n • c = 0) (h : ShortExact i r) :
    ∃ b : E →+ A, ∀ a : A, b (i a) = n • a := by
  have hex : ∀ e : E, ∃ a : A, i a = n • e := by
    intro e
    apply (h.2.2 _).mp
    rw [map_nsmul, hc]
  let b : E → A := fun e => Classical.choose (hex e)
  have hb : ∀ e : E, i (b e) = n • e := fun e => Classical.choose_spec (hex e)
  let b' : E →+ A := {
    toFun := b
    map_zero' := h.1 (by rw [hb, smul_zero, map_zero])
    map_add' := fun x y => h.1 (by rw [hb, smul_add, map_add, hb, hb]) }
  refine ⟨b', fun a => ?_⟩
  change b (i a) = n • a
  apply h.1
  rw [hb, map_nsmul]

/-- A map annihilating the image of the left map factors through the right map. -/
private theorem through_right (h : ShortExact i r) (k : E →+ B)
    (hk : ∀ a : A, k (i a) = 0) : ∃ f : C →+ B, ∀ e : E, f (r e) = k e := by
  have hsame : ∀ x y : E, r x = r y → k x = k y := by
    intro x y hxy
    obtain ⟨a, ha⟩ := (h.2.2 (x - y)).mp (by rw [map_sub, hxy, sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub, ← ha, hk]
  let s : C → E := fun c => Classical.choose (h.2.1 c)
  have hs : ∀ c : C, r (s c) = c := fun c => Classical.choose_spec (h.2.1 c)
  let f : C →+ B := {
    toFun := fun c => k (s c)
    map_zero' := (hsame (s 0) 0 (by rw [hs, map_zero])).trans (map_zero k)
    map_add' := fun x y =>
      (hsame (s (x + y)) (s x + s y) (by rw [hs, map_add, hs, hs])).trans
        (map_add k _ _) }
  exact ⟨f, fun e => hsame _ _ (hs (r e))⟩

/-- The elementary short five lemma for a map over the identity endpoints. -/
private theorem bijective_over_endpoints {j : A →+ B} {p : B →+ C}
    (h : ShortExact i r) (h' : ShortExact j p) (φ : E →+ B)
    (hl : ∀ a : A, φ (i a) = j a) (hr : ∀ e : E, p (φ e) = r e) :
    Function.Bijective φ := by
  have hzero : ∀ e : E, φ e = 0 → e = 0 := by
    intro e he
    obtain ⟨a, rfl⟩ := (h.2.2 e).mp (by rw [← hr, he, map_zero])
    have ha : a = 0 := h'.1 (by rw [← hl, he, map_zero])
    rw [ha, map_zero]
  constructor
  · intro x y hxy
    exact sub_eq_zero.mp (hzero (x - y) (by rw [map_sub, hxy, sub_self]))
  · intro y
    obtain ⟨e, he⟩ := h.2.1 (p y)
    obtain ⟨a, ha⟩ := (h'.2.2 (y - φ e)).mp (by rw [map_sub, hr, he, sub_self])
    exact ⟨i a + e, by rw [map_add, hl, ha, sub_add_cancel]⟩

end Exact

theorem realizes.{w,u,v} (n : ℕ) (A : Type u) (C : Type v)
    [AddCommGroup A] [AddCommGroup C] (ha : ∀ a : A, n • a = 0 → a = 0) :
    Realizes.{w,u,v} n A C := by
  refine ⟨middle_exact n ha, ?_⟩
  intro hc E _ i r h
  obtain ⟨b, hb⟩ := lift_multiple n hc h
  let π := QuotientAddGroup.mk' (multiples n A)
  obtain ⟨f, hf⟩ := through_right h (π.comp b) (by
    intro a
    change QuotientAddGroup.mk' (multiples n A) (b (i a)) = 0
    rw [hb, reduce_multiple])
  let φ : E →+ middle n f := {
    toFun := fun e => ⟨(b e, r e), (hf e).symm⟩
    map_zero' := Subtype.ext (Prod.ext (map_zero b) (map_zero r))
    map_add' := fun x y => Subtype.ext (Prod.ext (map_add b x y) (map_add r x y)) }
  have hl : ∀ a : A, φ (i a) = middleIn n f a := by
    intro a
    apply Subtype.ext
    exact Prod.ext (hb a) ((h.2.2 (i a)).mpr ⟨a, rfl⟩)
  have hr : ∀ e : E, middleOut n f (φ e) = r e := fun _ => rfl
  have hφ := bijective_over_endpoints h (middle_exact n ha f) φ hl hr
  exact ⟨f, AddEquiv.ofBijective φ hφ, hl, hr⟩

end K1150
