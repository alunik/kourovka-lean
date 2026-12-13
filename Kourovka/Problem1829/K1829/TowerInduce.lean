import K1829.Defs

set_option autoImplicit false

namespace K1829.Tower

variable {X U Q : Type} [Group X] [Group U] [Group Q]
  (i : U →* X) (a : U →* MulAut Q)

/-- Functions on X with prescribed left U-equivariance, one copy of Q on each orbit. -/
def space : Subgroup (X → Q) where
  carrier := {f | ∀ (u : U) (x : X), f (i u * x) = a u (f x)}
  one_mem' := by intro u x; simp
  mul_mem' := by
    intro f g hf hg u x
    simp only [Pi.mul_apply, hf u x, hg u x, map_mul]
  inv_mem' := by
    intro f hf u x
    simp only [Pi.inv_apply, hf u x, map_inv]

theorem space_isPGroup [Finite X] [Finite Q] {q : ℕ} (hq : q.Prime)
    (hQ : IsPGroup q Q) : IsPGroup q (space i a) := by
  let _ : Fact q.Prime := ⟨hq⟩
  apply IsPGroup.to_subgroup
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hQ
  rw [IsPGroup.iff_card, Nat.card_fun, hm, ← pow_mul]
  exact ⟨_, rfl⟩

def shift (x : X) (f : space i a) : space i a :=
  ⟨fun y => f.val (y * x), fun u y => by
    change f.val (i u * y * x) = a u (f.val (y * x))
    rw [mul_assoc]
    exact f.property u _⟩

def induced : X →* MulAut (space i a) where
  toFun x :=
    { toFun := shift i a x
      invFun := shift i a x⁻¹
      left_inv := by
        intro f
        apply Subtype.ext
        funext y
        change f.val (y * x⁻¹ * x) = f.val y
        rw [inv_mul_cancel_right]
      right_inv := by
        intro f
        apply Subtype.ext
        funext y
        change f.val (y * x * x⁻¹) = f.val y
        rw [mul_inv_cancel_right]
      map_mul' := by intros; rfl }
  map_one' := by
    apply DFunLike.ext
    intro f
    apply Subtype.ext
    funext y
    change f.val (y * 1) = f.val y
    rw [mul_one]
  map_mul' := by
    intro x y
    apply DFunLike.ext
    intro f
    apply Subtype.ext
    funext z
    change f.val (z * (x * y)) = f.val (z * x * y)
    rw [mul_assoc]

def evaluation : space i a →* Q where
  toFun f := f.val 1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem eval_induced (u : U) (f : space i a) :
    evaluation i a (induced i a (i u) f) = a u (evaluation i a f) := by
  change f.val (1 * i u) = a u (f.val 1)
  simpa only [one_mul, mul_one] using f.property u 1

noncomputable def supported (z : Q) : X → Q :=
  Function.extend i (fun u => a u z) (fun _ => 1)

theorem supported_at (hi : Function.Injective i) (z : Q) (u : U) :
    supported i a z (i u) = a u z :=
  hi.extend_apply (fun t => a t z) (fun _ => 1) u

theorem supported_off (z : Q) {x : X} (hx : x ∉ i.range) :
    supported i a z x = 1 :=
  Function.extend_apply' (f := i) (fun t => a t z) (fun _ => 1) x hx

noncomputable def includeAtOne (hi : Function.Injective i) : Q →* space i a where
  toFun z := ⟨supported i a z, by
    intro u x
    by_cases hx : x ∈ i.range
    · obtain ⟨v, rfl⟩ := hx
      rw [← map_mul, supported_at i a hi, supported_at i a hi, map_mul, MulAut.mul_apply]
    · have hn : i u * x ∉ i.range := by
        intro h
        exact hx ((i.range.mul_mem_cancel_left (show i u ∈ i.range from ⟨u, rfl⟩)).mp h)
      rw [supported_off i a z hn, supported_off i a z hx, map_one]⟩
  map_one' := by
    apply Subtype.ext
    funext x
    change supported i a 1 x = 1
    by_cases hx : x ∈ i.range
    · obtain ⟨u, rfl⟩ := hx
      rw [supported_at i a hi, map_one]
    · exact supported_off i a 1 hx
  map_mul' := by
    intro z w
    apply Subtype.ext
    funext x
    change supported i a (z*w) x = supported i a z x * supported i a w x
    by_cases hx : x ∈ i.range
    · obtain ⟨u, rfl⟩ := hx
      rw [supported_at i a hi, supported_at i a hi, supported_at i a hi, map_mul]
    · rw [supported_off i a (z*w) hx, supported_off i a z hx, supported_off i a w hx, one_mul]

theorem eval_include (hi : Function.Injective i) (z : Q) :
    evaluation i a (includeAtOne i a hi z) = z := by
  change supported i a z 1 = z
  simpa only [map_one, MulAut.one_apply] using supported_at i a hi z 1

theorem include_induced (hi : Function.Injective i) (u : U) (z : Q) :
    includeAtOne i a hi (a u z) = induced i a (i u) (includeAtOne i a hi z) := by
  apply Subtype.ext
  funext x
  change supported i a (a u z) x = supported i a z (x * i u)
  by_cases hx : x ∈ i.range
  · obtain ⟨v, rfl⟩ := hx
    rw [← map_mul, supported_at i a hi, supported_at i a hi, map_mul, MulAut.mul_apply]
  · have hn : x * i u ∉ i.range := by
      intro h
      exact hx ((i.range.mul_mem_cancel_right (show i u ∈ i.range from ⟨u, rfl⟩)).mp h)
    rw [supported_off i a _ hx, supported_off i a z hn]

theorem commute_include (hi : Function.Injective i) (f : space i a)
    (hf : evaluation i a f = 1) (z : Q) : Commute f (includeAtOne i a hi z) := by
  change f.val 1 = 1 at hf
  change f * includeAtOne i a hi z = includeAtOne i a hi z * f
  apply Subtype.ext
  funext x
  change f.val x * supported i a z x = supported i a z x * f.val x
  by_cases hx : x ∈ i.range
  · obtain ⟨v, rfl⟩ := hx
    have hv : f.val (i v) = 1 := by
      simpa only [mul_one, hf, map_one] using f.property v 1
    rw [hv, one_mul, mul_one]
  · rw [supported_off i a z hx, one_mul, mul_one]

end K1829.Tower
