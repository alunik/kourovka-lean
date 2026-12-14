import K516.Basic

noncomputable section
namespace K516

variable {A B C : Type*} [Group A] [Group B] [Group C]

/-- Rotation of the three coordinates to the left. -/
def W.act (A : Type*) [Group A] : Multiplicative (Fin 3) →* MulAut (Fin 3 → A) where
  toFun b :=
    { toFun := fun v i => v (i + b.toAdd)
      invFun := fun v i => v (i - b.toAdd)
      left_inv := by intro v; funext i; simp
      right_inv := by intro v; funext i; simp
      map_mul' := by intros; rfl }
  map_one' := by ext v i; change v (i + 0) = v i; rw [add_zero]
  map_mul' := by intros b c; ext v i; change v (i + (b.toAdd + c.toAdd)) = v (i + b.toAdd + c.toAdd); rw [add_assoc]

@[simp] theorem W.act_apply (b : Multiplicative (Fin 3)) (v : Fin 3 → A) (i : Fin 3) :
    W.act A b v i = v (i + b.toAdd) := rfl

/-- The three coordinates with their cyclic action. -/
abbrev W (A : Type*) [Group A] := SemidirectProduct (Fin 3 → A) (Multiplicative (Fin 3)) (W.act A)

/-- The first coordinate subgroup. -/
def j : A →* W A where
  toFun a := ⟨![a, 1, 1], 1⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    funext i
    fin_cases i <;> rfl
  map_mul' a b := by
    apply SemidirectProduct.ext _ (one_mul _).symm
    funext i
    change ![a * b,1,1] i = ![a,1,1] i * ![b,1,1] (i + 0)
    rw [add_zero]
    fin_cases i <;> simp

theorem j_injective : Function.Injective (j (A := A)) :=
  fun _ _ h => congrArg (fun t : W A => t.left 0) h

def first (p q u _v : A) : W A := ⟨![p, q, u], 1⟩
def second (_p _q _u v : A) : W A := ⟨![1, 1, v], Multiplicative.ofAdd 1⟩

def W.map (f : A →* B) : W A →* W B where
  toFun z := ⟨fun i => f (z.left i), z.right⟩
  map_one' := SemidirectProduct.ext (funext fun _ => map_one f) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext fun _ => map_mul f _ _) rfl

@[simp] theorem W.map_left (f : A →* B) (z : W A) (i : Fin 3) :
    (W.map f z).left i = f (z.left i) := rfl

@[simp] theorem W.map_right (f : A →* B) (z : W A) :
    (W.map f z).right = z.right := rfl

theorem W.map_injective (f : A →* B) (hf : Function.Injective f) :
    Function.Injective (W.map f) := by
  intro t s h
  exact SemidirectProduct.ext
    (funext fun i => hf (congrArg (fun z : W B => z.left i) h))
    (congrArg (fun z : W B => z.right) h)

theorem W.map_comp (g : B →* C) (f : A →* B) :
    W.map (g.comp f) = (W.map g).comp (W.map f) := rfl

@[simp] theorem W.map_id : W.map (MonoidHom.id A) = MonoidHom.id (W A) := rfl

@[simp] theorem W.map_j (f : A →* B) (a : A) :
    W.map f (j a) = j (f a) := by
  refine SemidirectProduct.ext ?_ rfl
  funext i
  change f (![a,1,1] i) = ![f a,1,1] i
  fin_cases i <;> simp

@[simp] theorem W.map_first (f : A →* B) (p q u v : A) :
    W.map f (first p q u v) = first (f p) (f q) (f u) (f v) := by
  refine SemidirectProduct.ext ?_ rfl
  funext i
  fin_cases i <;> rfl

@[simp] theorem W.map_second (f : A →* B) (p q u v : A) :
    W.map f (second p q u v) = second (f p) (f q) (f u) (f v) := by
  refine SemidirectProduct.ext ?_ rfl
  funext i
  change f (![1,1,v] i) = ![1,1,f v] i
  fin_cases i <;> simp

end K516
