import K725.Defs

/-!
The outer selector. The control letters reflect the integer coordinate.
The third letter acts separately on each fiber. Its nontrivial entries
are confined to 4 and the positive multiples of 8.
-/

namespace K725
noncomputable section
namespace OuterSelector

variable {Ω : Type}

abbrev P (Ω : Type) := Equiv.Perm (ℤ × Ω)

def reflect (u : ℤ) : P Ω where
  toFun x := (u - x.1, x.2)
  invFun x := (u - x.1, x.2)
  left_inv := by rintro ⟨r, x⟩; simp
  right_inv := by rintro ⟨r, x⟩; simp

def shift (u : ℤ) : P Ω where
  toFun x := (x.1 + u, x.2)
  invFun x := (x.1 - u, x.2)
  left_inv := by rintro ⟨r, x⟩; simp
  right_inv := by rintro ⟨r, x⟩; simp

def fibers (f : ℤ → Equiv.Perm Ω) : P Ω where
  toFun x := (x.1, f x.1 x.2)
  invFun x := (x.1, (f x.1)⁻¹ x.2)
  left_inv := by rintro ⟨r, x⟩; simp
  right_inv := by rintro ⟨r, x⟩; simp

theorem reflect_sq (u : ℤ) : (reflect u : P Ω) * reflect u = 1 := by
  apply Equiv.ext
  rintro ⟨r, x⟩
  change (u - (u - r), x) = (r, x)
  simp

theorem reflect_mul (u v : ℤ) :
    (reflect u : P Ω) * reflect v = shift (u-v) := by
  apply Equiv.ext
  rintro ⟨r, x⟩
  change (u - (v-r), x) = (r + (u-v), x)
  congr 1
  omega

theorem shift_mul (u v : ℤ) :
    (shift u : P Ω) * shift v = shift (u+v) := by
  apply Equiv.ext
  rintro ⟨r, x⟩
  change (r + v + u, x) = (r + (u+v), x)
  congr 1
  omega

theorem shift_pow (u : ℤ) (n : ℕ) :
    (shift u : P Ω)^n = shift (u * n) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero]
    apply Equiv.ext
    rintro ⟨r, x⟩
    change (r, x) = (r + 0, x)
    simp
  | succ n ih =>
    rw [pow_succ, ih, shift_mul, Nat.cast_succ, mul_add, mul_one]

theorem fibers_mul (f g : ℤ → Equiv.Perm Ω) :
    fibers f * fibers g = fibers (fun r => f r * g r) := by
  apply Equiv.ext
  intro x
  rfl

theorem fibers_inv (f : ℤ → Equiv.Perm Ω) :
    (fibers f)⁻¹ = fibers (fun r => (f r)⁻¹) := by
  apply Equiv.ext
  intro x
  rfl

theorem fibers_one : fibers (fun _ => (1 : Equiv.Perm Ω)) = 1 := by
  apply Equiv.ext
  intro x
  rfl

theorem fibers_bracket (f g : ℤ → Equiv.Perm Ω) :
    bracket (fibers f) (fibers g) = fibers (fun r => bracket (f r) (g r)) := by
  simp only [bracket, fibers_inv, fibers_mul]

theorem fibers_sq (f : ℤ → Equiv.Perm Ω) (hf : ∀ r, f r * f r = 1) :
    fibers f * fibers f = 1 := by
  simp only [fibers_mul, hf, fibers_one]

def embed : Equiv.Perm Ω →* P Ω where
  toFun h := fibers (fun r => if r = 0 then h else 1)
  map_one' := by simp [fibers_one]
  map_mul' h k := by
    rw [fibers_mul]
    apply congrArg fibers
    funext r
    by_cases hr : r = 0 <;> simp [hr]

theorem embed_inj : Function.Injective (embed (Ω := Ω)) := by
  intro a b h
  apply Equiv.ext
  intro x
  have hh := congrArg (fun f : P Ω => (f (0, x)).2) h
  change a x = b x at hh
  exact hh

/- If the controls include a reflection and a fiber permutation, their
fourth power is trivial because the reflected support is disjoint. -/
theorem reflect_fibers_four (u : ℤ) (hu : u ≤ 0)
    (f : ℤ → Equiv.Perm Ω) (hf : ∀ r, f r * f r = 1)
    (hpos : ∀ r, r ≤ 0 → f r = 1) :
    (reflect u * fibers f)^4 = 1 := by
  have h : (reflect u * fibers f)^2 = fibers (fun r => f (u-r) * f r) := by
    rw [sq]
    apply Equiv.ext
    rintro ⟨r, x⟩
    change (u - (u-r), f (u-r) (f r x)) = (r, f (u-r) (f r x))
    rw [sub_sub_cancel]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h, sq]
  apply fibers_sq
  intro r
  by_cases hr : r ≤ 0
  · simp [hpos r hr, hf]
  · simp [hpos (u-r) (by omega), hf]

theorem swap_four (a b : P Ω) (h : (a*b)^4 = 1) : (b*a)^4 = 1 := by
  apply mul_left_cancel (a := a)
  calc
    a * (b*a)^4 = (a*b)^4 * a := by
      simp only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq, mul_assoc]
    _ = a * 1 := by rw [h, one_mul, mul_one]

theorem controls (X Y Z : P Ω)
    (hX : X*X = 1) (hY : Y*Y = 1) (hZ : Z*Z = 1)
    (hXZ : (X*Z)^4 = 1) (hYZ : (Y*Z)^4 = 1)
    (a b : P Ω) (ha : a ∈ ({X,Y,Z} : Set _)) (hb : b ∈ ({X,Y,Z} : Set _)) :
    (a*b)^4 = 1 ∨ (a = X ∧ b = Y) ∨ (a = Y ∧ b = X) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
  · left; rw [hX, one_pow]
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl hXZ
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · left; rw [hY, one_pow]
  · exact Or.inl hYZ
  · exact Or.inl (swap_four _ _ hXZ)
  · exact Or.inl (swap_four _ _ hYZ)
  · left; rw [hZ, one_pow]

theorem code_four (a b c : P Ω) (h : (a*b)^4 = 1) (i : ℕ) :
    code a b c i = 1 := by
  have hm (s : ℕ) : moved a b c s = c := by simp [moved, h]
  have hc : bracket c c = 1 := by unfold bracket; group
  simp only [code, hm, hc]
  simp [bracket]

/- With three reflection letters, both arguments of the last bracket
are translations. -/
theorem shift_conj_reflect (k w : ℤ) :
    (shift k : P Ω)⁻¹ * reflect w * shift k = reflect (w - 2*k) := by
  apply Equiv.ext
  rintro ⟨r, x⟩
  change (w - (r+k) - k, x) = (w - 2*k - r, x)
  congr 1
  omega

theorem bracket_reflect (u v : ℤ) :
    bracket (reflect u : P Ω) (reflect v) = shift (2*(u-v)) := by
  apply Equiv.ext
  rintro ⟨r, x⟩
  change (u - (v - (u - (v - r))), x) = (r + 2*(u-v), x)
  congr 1
  omega

theorem bracket_shift_reflect (u v : ℤ) :
    bracket (shift u : P Ω) (reflect v) = shift (2*u) := by
  apply Equiv.ext
  rintro ⟨r, x⟩
  change (v - (v - r - u) + u, x) = (r + 2*u, x)
  congr 1
  omega

theorem bracket_shift (u v : ℤ) :
    bracket (shift u : P Ω) (shift v) = 1 := by
  apply Equiv.ext
  rintro ⟨r, x⟩
  change (r - v - u + v + u, x) = (r, x)
  congr 1
  omega

theorem code_reflect (u v w : ℤ) (i : ℕ) :
    code (reflect u : P Ω) (reflect v) (reflect w) i = 1 := by
  simp only [code, moved, reflect_mul, shift_pow, shift_conj_reflect,
    bracket_reflect, bracket_shift_reflect, bracket_shift]

/- Compute the selector on an arbitrary fiber permutation. -/
theorem shift_conj_fibers (k : ℤ) (f : ℤ → Equiv.Perm Ω) :
    (shift k)⁻¹ * fibers f * shift k = fibers (fun r => f (r+k)) := by
  apply Equiv.ext
  rintro ⟨r, x⟩
  change (r+k-k, f (r+k) x) = (r, f (r+k) x)
  rw [add_sub_cancel_right]

def value (f : ℤ → Equiv.Perm Ω) (k : ℤ) (i : ℕ) (r : ℤ) : Equiv.Perm Ω :=
  bracket (f (r + k * (↑(6 + 2*i : ℕ))) * f (r+k*2))
    (bracket (bracket (f (r+k*1)) (f (r+k*2))) (f (r+k*4)))

theorem code_fibers (u v : ℤ) (f : ℤ → Equiv.Perm Ω) (i : ℕ) :
    code (reflect u) (reflect v) (fibers f) i = fibers (value f ((u-v)*4) i) := by
  simp only [code, moved, reflect_mul, shift_pow, shift_conj_fibers,
    fibers_mul, fibers_bracket, Nat.cast_ofNat, Nat.cast_one]
  rfl

theorem value_trivial (f : ℤ → Equiv.Perm Ω) (k : ℤ) (i : ℕ) (r : ℤ)
    (h : f (r+k*1) = 1 ∨ f (r+k*2) = 1 ∨ f (r+k*4) = 1) :
    value f k i r = 1 := by
  unfold value
  rcases h with h | h | h <;> rw [h] <;> simp [bracket]

variable (p q : Equiv.Perm Ω) (d : ℕ → Equiv.Perm Ω)

def table (r : ℤ) : Equiv.Perm Ω :=
  if r = 4 then p else if r = 8 ∨ r = 16 then q
  else if 24 ≤ r ∧ r % 8 = 0 then d ((r - 24).toNat / 8) else 1

theorem table_sq (hp : p*p=1) (hq : q*q=1) (hd : ∀ i, d i * d i=1) (r : ℤ) :
    table p q d r * table p q d r = 1 := by
  unfold table
  split_ifs <;> first | exact hp | exact hq | apply hd | exact one_mul _

theorem table_support {r : ℤ} (h : table p q d r ≠ 1) :
    r = 4 ∨ (8 ≤ r ∧ r % 8 = 0) := by
  unfold table at h
  split_ifs at h <;> first | contradiction | omega

theorem table_pos (r : ℤ) (hr : r ≤ 0) : table p q d r = 1 := by
  by_contra h
  have := table_support p q d h
  omega

theorem table_d (i : ℕ) : table p q d (24 + 8 * (i : ℤ)) = d i := by
  have h : (24 + 8 * (i : ℤ) - 24).toNat / 8 = i := by omega
  unfold table
  split_ifs <;> first | exact congrArg d h | omega

theorem intended (i : ℕ) :
    code (reflect 0) (reflect (-1)) (fibers (table p q d)) i =
    embed (bracket (d i * q) (bracket (bracket p q) q)) := by
  rw [code_fibers, show ((0 - -1) * 4 : ℤ) = 4 by omega]
  change fibers _ = fibers (fun r => if r = 0 then
    bracket (d i * q) (bracket (bracket p q) q) else 1)
  apply congrArg fibers
  funext r
  by_cases hr : r = 0
  · subst r
    rw [ite_eq_left rfl, value, show (0 + 4 * (↑(6 + 2*i : ℕ)) : ℤ) = 24 + 8 * (i : ℤ) by omega,
      table_d]
    have h₁ : table p q d (0 + 4*1) = p := by rfl
    have h₂ : table p q d (0 + 4*2) = q := by rfl
    have h₄ : table p q d (0 + 4*4) = q := by rfl
    rw [h₁, h₂, h₄]
  · rw [ite_eq_right hr]
    apply value_trivial
    by_contra hh
    have h₁ := table_support p q d (r := r+4*1) (fun h => hh (.inl h))
    have h₂ := table_support p q d (r := r+4*2) (fun h => hh (.inr (.inl h)))
    omega

theorem reversed (i : ℕ) :
    code (reflect (-1)) (reflect 0) (fibers (table p q d)) i = 1 := by
  rw [code_fibers, show ((-1 - 0) * 4 : ℤ) = -4 by omega, ← fibers_one]
  apply congrArg fibers
  funext r
  apply value_trivial
  by_contra hh
  have h₁ := table_support p q d (r := r + -4*1) (fun h => hh (.inl h))
  have h₂ := table_support p q d (r := r + -4*2) (fun h => hh (.inr (.inl h)))
  have h₄ := table_support p q d (r := r + -4*4) (fun h => hh (.inr (.inr h)))
  omega

theorem separate [Nonempty Ω] (h : Equiv.Perm Ω)
    (hh : embed h * reflect 0 ∈
      ({reflect 0, reflect (-1), fibers (table p q d)} : Set (P Ω))) : h = 1 := by
  obtain ⟨x⟩ := ‹Nonempty Ω›
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with e | e | e
  · apply embed_inj
    rw [map_one]
    exact mul_right_cancel (e.trans (one_mul _).symm)
  · have he := congrArg (fun a : P Ω => (a (0, x)).1) e
    change (0 - 0 : ℤ) = -1 - 0 at he
    omega
  · have he := congrArg (fun a : P Ω => (a (1, x)).1) e
    change (0 - 1 : ℤ) = 1 at he
    omega

end OuterSelector

open OuterSelector in
theorem outer_exists {Ω : Type} [Nonempty Ω] (p q : Equiv.Perm Ω)
    (d : ℕ → Equiv.Perm Ω) (hp : p*p=1) (hq : q*q=1) (hd : ∀ i, d i * d i=1) :
    ∃ (X Y Z : Equiv.Perm (ℤ × Ω)) (emb : Equiv.Perm Ω →* Equiv.Perm (ℤ × Ω)),
      Function.Injective emb ∧ (∀ a ∈ ({X,Y,Z} : Set _), a*a=1) ∧
      (∀ i : ℕ, code X Y Z i = emb (bracket (d i * q) (bracket (bracket p q) q))) ∧
      (∀ a ∈ ({X,Y,Z} : Set _), ∀ b ∈ ({X,Y,Z} : Set _), ∀ c ∈ ({X,Y,Z} : Set _),
        (a ≠ X ∨ b ≠ Y ∨ c ≠ Z) → ∀ i : ℕ, code a b c i = 1) ∧
      (∀ h, emb h * X ∈ ({X,Y,Z} : Set _) → h=1) := by
  have ht := table_sq p q d hp hq hd
  have hz := fibers_sq _ ht
  have hxz := reflect_fibers_four 0 (by omega) _ ht (table_pos p q d)
  have hyz := reflect_fibers_four (-1) (by omega) _ ht (table_pos p q d)
  refine ⟨reflect 0, reflect (-1), fibers (table p q d), embed, embed_inj, ?_,
    intended p q d, ?_, separate p q d⟩
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with ha | ha | ha <;> rw [ha] <;> first | exact reflect_sq _ | exact hz
  · intro a ha b hb c hc hn i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases controls _ _ _ (reflect_sq _) (reflect_sq _) hz hxz hyz a b ha hb with
      h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact code_four a b c h i
    · rw [h₁, h₂]
      rcases hc with hc | hc | hc
      · rw [hc]; exact code_reflect _ _ _ _
      · rw [hc]; exact code_reflect _ _ _ _
      · exact False.elim (by simp [h₁, h₂, hc] at hn)
    · rw [h₁, h₂]
      rcases hc with hc | hc | hc
      · rw [hc]; exact code_reflect _ _ _ _
      · rw [hc]; exact code_reflect _ _ _ _
      · rw [hc]; exact reversed p q d i

end
end K725
