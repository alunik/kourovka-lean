import K1810.Defs

set_option autoImplicit false
namespace K1810

open SemidirectProduct

instance finiteSDP {N P : Type} [Group N] [Group P] [Finite N] [Finite P]
    {φ : P →* MulAut N} : Finite (N ⋊[φ] P) :=
  Finite.of_equiv (N × P) equivProd.symm

structure Graph (Λ E P : Type) [Group P] [MulAction P Λ] [MulAction P E] where
  src : E → Λ
  dst : E → Λ
  src_smul : ∀ (p : P) (e : E), src (p • e) = p • src e
  dst_smul : ∀ (p : P) (e : E), dst (p • e) = p • dst e

variable {T Λ E P : Type} [Group T] [Group P] [MulAction P Λ] [MulAction P E]

def powerAct (T : Type) [Group T] {ι P : Type} [Group P] (a : P → ι → ι)
    (ha : ∀ i, a 1 i = i) (hm : ∀ p q i, a (p * q) i = a p (a q i)) :
    P →* MulAut (ι → T) where
  toFun p :=
    { toFun := fun f i => f (a p⁻¹ i)
      invFun := fun f i => f (a p i)
      left_inv := by intro f; funext i; simp only [← hm, inv_mul_cancel, ha]
      right_inv := by intro f; funext i; simp only [← hm, mul_inv_cancel, ha]
      map_mul' := by intros; rfl }
  map_one' := by
    ext f i
    change f (a (1 : P)⁻¹ i) = f i
    rw [inv_one, ha]
  map_mul' p q := by
    ext f i
    change f (a (p*q)⁻¹ i) = f (a q⁻¹ (a p⁻¹ i))
    rw [mul_inv_rev, hm]

def onPower (T Λ P : Type) [Group T] [Group P] [MulAction P Λ] :
    P →* MulAut (Λ → T) :=
  powerAct T (fun p i => p • i) (one_smul P) (mul_smul)

abbrev Mid (T Λ P : Type) [Group T] [Group P] [MulAction P Λ] :=
  (Λ → T) ⋊[onPower T Λ P] P

theorem onPower_apply (p : P) (f : Λ → T) (i : Λ) :
    onPower T Λ P p f i = f (p⁻¹ • i) := rfl

def actZ (C : Graph Λ E P) (u : Mid T Λ P) (z : E × T) : E × T :=
  (u.right • z.1, u.left (C.src (u.right • z.1)) * z.2 * (u.left (C.dst (u.right • z.1)))⁻¹)

@[simp] theorem actZ_one (C : Graph Λ E P) (z : E × T) :
    actZ C (1 : Mid T Λ P) z = z := by
  simp [actZ]

theorem actZ_mul (C : Graph Λ E P) (u v : Mid T Λ P) (z : E × T) :
    actZ C (u * v) z = actZ C u (actZ C v z) := by
  simp [actZ, mul_smul, C.src_smul, C.dst_smul, onPower_apply, mul_assoc]

def onLow (T : Type) [Group T] (C : Graph Λ E P) : Mid T Λ P →* MulAut (E × T → T) :=
  powerAct T (actZ C) (actZ_one C) (actZ_mul C)

abbrev W (T : Type) [Group T] (C : Graph Λ E P) :=
  (E × T → T) ⋊[onLow T C] Mid T Λ P

theorem onLow_apply (C : Graph Λ E P) (u : Mid T Λ P) (f : E × T → T) (z : E × T) :
    onLow T C u f z = f (actZ C u⁻¹ z) := rfl

end K1810
