import K228.Word
noncomputable section
namespace K228
universe u
variable {G : Type u} [Group G] [LinearOrder G] {C : Sys G}

@[simp] theorem move_one (a : Atom C) : move 1 a = a := by simp [move]
@[simp] theorem move_move (g h : G) (a : Atom C) : move g (move h a) = move (g * h) a := by
  simp [move, mul_assoc]
@[simp] theorem revA_move (g : G) (a : Atom C) : revA (move g a) = move g (revA a) := rfl
@[simp] theorem revA_revA (a : Atom C) : revA (revA a) = a := by
  obtain ⟨d,r,b,f,h⟩ := a
  have h1 : - -b = b := neg_neg b
  have h2 : ∀ z, z + -b + b = z := fun z => neg_add_cancel_right z b
  simp [revA]
  exact ⟨h1, funext fun z => congrArg f (h2 z)⟩

namespace Word
@[ext] theorem ext {w v : Word C} (h : w.l = v.l) (k : w.g = v.g) : w = v := by
  cases w; cases v; simp_all
@[simp] theorem one_l : (1 : Word C).l = [] := rfl
@[simp] theorem one_g : (1 : Word C).g = 1 := rfl
@[simp] theorem mul_l (w v : Word C) : (w*v).l = w.l ++ v.l.map (move w.g) := rfl
@[simp] theorem mul_g (w v : Word C) : (w*v).g = w.g*v.g := rfl
@[simp] theorem star_l (w : Word C) : (star w).l =
    w.l.reverse.map (fun a => move w.g⁻¹ (revA a)) := rfl
@[simp] theorem star_g (w : Word C) : (star w).g = w.g⁻¹ := rfl
@[simp] theorem norm_l (k : G) (w : Word C) : (norm k w).l = w.l.map (move k) := rfl
@[simp] theorem norm_g (k : G) (w : Word C) : (norm k w).g = k * w.g * k⁻¹ := rfl
@[simp] theorem tail_l (g : G) : (tail g : Word C).l = [] := rfl
@[simp] theorem tail_g (g : G) : (tail g : Word C).g = g := rfl
@[simp] theorem single_l (a : Atom C) : (single a).l = [a] := rfl
@[simp] theorem single_g (a : Atom C) : (single a).g = 1 := rfl

instance : Monoid (Word C) where
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp [Function.comp_def, mul_assoc]

instance : StarMul (Word C) where
  star_involutive a := by ext <;> simp [Function.comp_def]
  star_mul a b := by ext <;> simp [Function.comp_def, mul_assoc]

@[simp] theorem tail_one : (tail 1 : Word C) = 1 := rfl
@[simp] theorem tail_mul (g h : G) : (tail (g*h) : Word C) = tail g * tail h := rfl
@[simp] theorem star_tail (g : G) : star (tail g : Word C) = tail g⁻¹ := rfl
@[simp] theorem star_single (a : Atom C) : star (single a) = single (revA a) := by ext <;> simp
@[simp] theorem norm_one (w : Word C) : norm 1 w = w := by ext <;> simp
@[simp] theorem norm_norm (h k : G) (w : Word C) : norm h (norm k w) = norm (h*k) w := by
  ext <;> simp [Function.comp_def, mul_assoc]
theorem norm_eq (k : G) (w : Word C) : norm k w = tail k * w * tail k⁻¹ := by ext <;> simp
@[simp] theorem norm_mul (k : G) (w v : Word C) : norm k (w*v) = norm k w * norm k v := by
  ext <;> simp [Function.comp_def, mul_assoc]
@[simp] theorem norm_star (k : G) (w : Word C) : norm k (star w) = star (norm k w) := by
  simp [norm_eq, mul_assoc]
@[simp] theorem norm_single (k : G) (a : Atom C) : norm k (single a) = single (move k a) := by
  ext <;> simp
@[simp] theorem len_mul (w v : Word C) : (w*v).len = w.len + v.len := by simp [len]
@[simp] theorem len_star (w : Word C) : (star w).len = w.len := by simp [len]
@[simp] theorem len_norm (k : G) (w : Word C) : (norm k w).len = w.len := by simp [len]
@[simp] theorem len_tail (g : G) : (tail g : Word C).len = 0 := rfl
@[simp] theorem len_single (a : Atom C) : (single a).len = 1 := rfl
end Word
end K228
