import K1810.Model
import K1810.LayerDefs

set_option autoImplicit false
namespace K1810

open SemidirectProduct
variable {T Λ E P : Type} [Group T] [Group P] [MulAction P Λ] [MulAction P E]

def topMap (T : Type) [Group T] (C : Graph Λ E P) : W T C →* P :=
  rightHom.comp rightHom

theorem topMap_surj (T : Type) [Group T] (C : Graph Λ E P) :
    Function.Surjective (topMap T C) :=
  fun p => ⟨inr (inr p), rfl⟩

def allEdges (Λ P : Type) [Group P] [MulAction P Λ] : Graph Λ (Λ × Λ) P where
  src := Prod.fst
  dst := Prod.snd
  src_smul _ _ := rfl
  dst_smul _ _ := rfl

def translateEdges (Λ : Type) [MulAction P Λ] (H : Subgroup P) (r : P)
    (hc : ∀ p : H, (p : P) * r = r * p) : Graph Λ Λ H where
  src := id
  dst i := r • i
  src_smul _ _ := rfl
  dst_smul p i := by
    change r • ((p : P) • i) = (p : P) • (r • i)
    rw [← mul_smul, ← mul_smul, hc]

def above (T Λ : Type) [Group T] [MulAction P Λ] (H : Subgroup P) :
    Subgroup (W T (allEdges Λ P)) :=
  H.comap (topMap T (allEdges Λ P))

theorem above_sn (T Λ : Type) [Group T] [MulAction P Λ] {H : Subgroup P}
    (hs : H.IsSubnormal) : (above T Λ H).IsSubnormal :=
  hs.comap _

theorem above_sup (T Λ : Type) [Group T] [MulAction P Λ] {H K : Subgroup P}
    (hs : H ⊔ K = ⊤) : above T Λ H ⊔ above T Λ K = ⊤ := by
  unfold above
  rw [Subgroup.comap_sup_eq _ _ _ (topMap_surj _ _), hs, Subgroup.comap_top]

variable (T Λ) (H : Subgroup P) (r : P) (hc : ∀ p : H, (p : P) * r = r * p)

def trimMid : above T Λ H →* Mid T Λ H where
  toFun w := ⟨w.1.right.left, ⟨w.1.right.right, w.2⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def trim : above T Λ H →* W T (translateEdges Λ H r hc) where
  toFun w := ⟨fun z => w.1.left ((z.1, r • z.1), z.2), trimMid T Λ H w⟩
  map_one' := rfl
  map_mul' w v := by
    apply SemidirectProduct.ext
    · funext z
      change (w.1 * v.1).left ((z.1, r • z.1), z.2) =
        w.1.left ((z.1,r • z.1),z.2) *
          onLow T (translateEdges Λ H r hc) (trimMid T Λ H w)
            (fun z => v.1.left ((z.1,r • z.1),z.2)) z
      rw [mul_left, Pi.mul_apply, onLow_apply, onLow_apply, ← map_inv]
      let p : H := (trimMid T Λ H w⁻¹).right
      let u : Λ → T := w.1.right⁻¹.left
      change w.1.left _ * v.1.left
        (((p : P) • z.1, (p : P) • (r • z.1)), u ((p : P) • z.1) * z.2 *
          (u ((p : P) • (r • z.1)))⁻¹) =
        w.1.left _ * v.1.left
        (((p : P) • z.1, r • ((p : P) • z.1)), u ((p : P) • z.1) * z.2 *
          (u (r • ((p : P) • z.1)))⁻¹)
      rw [← mul_smul, ← mul_smul, hc]
    · exact map_mul (trimMid T Λ H) w v

theorem trim_surj : Function.Surjective (trim T Λ H r hc) := by
  intro g
  refine ⟨⟨⟨fun z => g.left (z.1.1,z.2), ⟨g.right.left,g.right.right.val⟩⟩, ?_⟩, ?_⟩
  · exact g.right.right.property
  · rfl

variable {Λ}
def avoids (T : Type) [Group T] (C : Graph Λ E P) (z : E × T) : Subgroup (W T C) :=
  (MonoidHom.ker (Pi.evalMonoidHom (fun _ : E × T => T) z)).map inl

theorem trim_ker (i : Λ) (t : T) :
    (trim T Λ H r hc).ker.map (above T Λ H).subtype ≤
      avoids T (allEdges Λ P) ((i,r • i),t) := by
  rintro _ ⟨g,hg,rfl⟩
  change trim T Λ H r hc g = 1 at hg
  have hu := congrArg (fun u => u.right.left) hg
  have hp := congrArg (fun u => u.right.right.val) hg
  refine ⟨g.1.left, ?_, ?_⟩
  · exact congrArg (fun u => u.left (i,t)) hg
  · exact SemidirectProduct.ext rfl (SemidirectProduct.ext hu.symm hp.symm)

theorem factor_not_le_avoids [Nontrivial T] (C : Graph Λ E P) (z : E × T) :
    ¬ (factor T z).map inl ≤ avoids T C z := by
  classical
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  let f : E × T → T := fun j => if j = z then t else 1
  have hf : f ∈ factor T z := by
    intro j hj
    simp [f, hj]
  intro h
  obtain ⟨g,hg,he⟩ := h (Subgroup.mem_map_of_mem inl hf)
  have : g = f := inl_injective he
  subst g
  change f z = 1 at hg
  exact ht (by simpa [f] using hg)
end K1810
