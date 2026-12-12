import K1252.FiberRegular

/-!
For a bi-ordered input fiber, regularity of its substituted orbit forces
isomorphic stabilizers. The standard basis theorem then identifies
the two basis types, without any finiteness assumption.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {ι κ : Type}

section Translations
variable {G : Type} [Group G] [LinearOrder G] [MulRightMono G]

def translate (G : Type) [Group G] [LinearOrder G] [MulRightMono G] : G →* Perm G where
  toFun g := MulOpposite.op (OrderIso.mulRight g)
  map_one' := perm_ext fun v => mul_one v
  map_mul' g h := perm_ext fun v => (mul_assoc v g h).symm

@[simp] theorem act_translate (v g : G) : act v (translate G g) = v * g := rfl

theorem walk_translate (A : ι → G) (v : G) (w : FreeGroup ι) :
    walk (translate G ∘ A) v w = v * FreeGroup.lift A w := by
  have h : FreeGroup.lift (translate G ∘ A) = (translate G).comp (FreeGroup.lift A) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  rw [walk, h, MonoidHom.comp_apply, act_translate]

theorem bijective_of_regular_translation (A : ι → G) (h : Regular (translate G ∘ A)) :
    Function.Bijective (FreeGroup.lift A) := by
  have e : walk (translate G ∘ A) 1 = FreeGroup.lift A := by
    funext w
    rw [walk_translate, one_mul]
  exact e ▸ h 1

variable [MulLeftMono G]

theorem translate_sup (g h : G) : translate G (g ⊔ h) = translate G g ⊔ translate G h := by
  apply perm_ext; intro v
  rw [act_sup, act_translate, act_translate, act_translate, mul_sup]

theorem translate_inf (g h : G) : translate G (g ⊓ h) = translate G g ⊓ translate G h := by
  apply perm_ext; intro v
  rw [act_inf, act_translate, act_translate, act_translate, mul_inf]

theorem eval_translate (t : Term ι) (A : ι → G) :
    t.eval (translate G ∘ A) = translate G (t.eval A) := by
  induction t <;> simp_all only [Term.eval, Function.comp_apply, map_one, map_inv, map_mul,
    translate_sup, translate_inf]

theorem run_translate (T : κ → Term ι) (A : ι → G) :
    run T (translate G ∘ A) = translate G ∘ run T A :=
  funext fun i => eval_translate _ _

end Translations

def letterAction (ι : Type) [LinearOrder (FreeGroup ι)] [MulRightMono (FreeGroup ι)] :
    ι → Perm (FreeGroup ι) := translate (FreeGroup ι) ∘ FreeGroup.of

theorem regular_letterAction (ι : Type) [LinearOrder (FreeGroup ι)] [MulRightMono (FreeGroup ι)] :
    Regular (letterAction ι) := by
  have he : FreeGroup.lift (@FreeGroup.of ι) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i; simp
  intro v
  have h : walk (letterAction ι) v = Equiv.mulLeft v := by
    funext w
    rw [letterAction, walk_translate, he]
    rfl
  rw [h]
  exact (Equiv.mulLeft v).bijective

def rankIso (T : κ → Term ι)
    [LinearOrder (FreeGroup ι)] [MulLeftMono (FreeGroup ι)] [MulRightMono (FreeGroup ι)]
    (h : Regular (run T (letterAction ι))) : FreeGroup κ ≃* FreeGroup ι :=
  MulEquiv.ofBijective (FreeGroup.lift (run T FreeGroup.of))
    (bijective_of_regular_translation _ (by rw [letterAction, run_translate] at h; exact h))

def Tree.stabilizerIso {D : Type} [LinearOrder D] {X : ι → Perm D} {Y : κ → Perm D}
    {p : D} (R : Tree X p) (U : Tree Y p) {T : κ → Term ι} (hY : run T X = Y)
    [LinearOrder (FreeGroup R.Basis)] [MulLeftMono (FreeGroup R.Basis)]
    [MulRightMono (FreeGroup R.Basis)]
    (h : Regular (run T (block X (R.extend (letterAction R.Basis))))) :
    FreeGroup U.Basis ≃* FreeGroup R.Basis :=
  rankIso (R.induced U T) ((R.regular_induced_iff U hY _).mp h)

theorem equal_rank (f : FreeGroup ι ≃* FreeGroup κ) : Nonempty (ι ≃ κ) :=
  ⟨Equiv.ofFreeGroupEquiv f⟩

end K1252.Fiber
