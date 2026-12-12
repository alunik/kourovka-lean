import K1352.SumSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs

namespace K1352.Forest
noncomputable section
variable {I X : Type} {T : I → Theory} (F : Forest T X)

theorem sum_avoids_var {n k : ℕ} (h : k ≠ n) : F.avoids n (F.v k) :=
  (F.var_support k _).mpr h

theorem sum_real_map {f : X → X} (hf : Endo F.m f) (u : F.Unary) (x : X) :
    f (F.real u x) = F.real u (f x) := by
  refine u.property.1 (f ∘ F.sub (fun _ => x)) (F.sub (fun _ => f x))
    (fun i => (hf i).comp (F.endo_sub _ i)) (F.endo_sub _) ?_
  intro k _
  simp

theorem sum_real_self (u : F.Unary) : F.real u (F.v 0) = u.val := by
  refine u.property.1 _ id (F.endo_sub _) (fun _ => Pres.ident _) ?_
  intro k hk
  simp [Set.mem_singleton_iff.mp hk]

theorem sum_real_supported {x : X} {s : Set ℕ} (u : F.Unary) (hx : F.supported x s) :
    F.supported (F.real u x) s := by
  intro f g hf hg he
  rw [F.sum_real_map hf, F.sum_real_map hg, hx f g hf hg he]

variable [AddCommGroup X]
variable (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y)

abbrev sv (s : Finset ℕ) := ∑ k ∈ s, F.v k
abbrev beta := F.sub (fun _ => F.v 0 + F.v 1)

def shear (a : ℕ) (t : X) := F.sub (fun k => if k = a then F.v a + t else F.v k)

theorem endo_shear (a : ℕ) (t : X) : Endo F.m (F.shear a t) := F.endo_sub _

@[simp] theorem shear_at (a : ℕ) (t : X) : F.shear a t (F.v a) = F.v a + t := by
  simp [shear]

theorem shear_away {k a : ℕ} (t : X) (h : k ≠ a) : F.shear a t (F.v k) = F.v k := by
  simp [shear, h]

theorem shear_fixed {x : X} {a : ℕ} (t : X) (hx : F.avoids a x) : F.shear a t x = x :=
  hx _ id (F.endo_shear _ _) (fun _ => Pres.ident _) (fun _ h => F.shear_away t h)

include hadd

theorem sum_map_zero {f : X → X} (hf : Endo F.m f) : f 0 = 0 :=
  map_zero (AddMonoidHom.mk' f (hadd f hf))

theorem sum_map_neg {f : X → X} (hf : Endo F.m f) (x : X) : f (-x) = -f x :=
  map_neg (AddMonoidHom.mk' f (hadd f hf)) x

theorem sum_map_sv {f : X → X} (hf : Endo F.m f) (A : Finset ℕ) :
    f (F.sv A) = ∑ k ∈ A, f (F.v k) :=
  map_sum (AddMonoidHom.mk' f (hadd f hf)) F.v A

theorem sum_sv_support (A : Finset ℕ) : F.supported (F.sv A) ↑A := by
  intro f g hf hg he
  rw [F.sum_map_sv hadd hf, F.sum_map_sv hadd hg]
  exact Finset.sum_congr rfl he

theorem sum_avoids_neg {n : ℕ} {t : X} (ht : F.avoids n t) : F.avoids n (-t) := by
  intro f g hf hg he
  rw [F.sum_map_neg hadd hf, F.sum_map_neg hadd hg, ht f g hf hg he]

theorem shear_left {a : ℕ} {t : X} (ht : F.avoids a t) (x : X) :
    F.shear a (-t) (F.shear a t x) = x := by
  suffices h : F.shear a (-t) ∘ F.shear a t = id from congrFun h x
  apply F.ext_endo (fun i => (F.endo_shear _ _ i).comp (F.endo_shear _ _ i))
    (fun _ => Pres.ident _)
  intro k
  by_cases h : k = a
  · subst k
    simp only [Function.comp_apply, id_eq, F.shear_at, hadd _ (F.endo_shear a (-t)),
      F.shear_fixed (-t) ht, add_assoc, neg_add_cancel, add_zero]
  · simp [F.shear_away _ h]

theorem shear_right {a : ℕ} {t : X} (ht : F.avoids a t) (x : X) :
    F.shear a t (F.shear a (-t) x) = x := by
  simpa using F.shear_left hadd (F.sum_avoids_neg hadd ht) x

theorem shear_avoids {n : ℕ} {t x : X} (a : ℕ) (ht : F.avoids n t) (hx : F.avoids n x) :
    F.avoids n (F.shear a t x) := by
  intro f g hf hg he
  refine hx (f ∘ F.shear a t) (g ∘ F.shear a t)
    (fun i => (hf i).comp (F.endo_shear _ _ i))
    (fun i => (hg i).comp (F.endo_shear _ _ i)) ?_
  intro k hk
  by_cases h : k = a
  · subst k
    simp only [Function.comp_apply, F.shear_at, hadd _ hf, hadd _ hg, ht f g hf hg he,
      he a hk]
  · simpa only [Function.comp_apply, F.shear_away _ h] using he k hk

theorem shear_dep {n a : ℕ} {t : X} (ha : F.avoids a t) (hn : F.avoids n t) (x : X) :
    ¬ F.avoids n (F.shear a t x) ↔ ¬ F.avoids n x := by
  apply not_congr
  refine ⟨fun h => ?_, F.shear_avoids hadd a hn⟩
  have hh := F.shear_avoids hadd a (F.sum_avoids_neg hadd hn) h
  rwa [F.shear_left hadd ha] at hh

theorem shear_transport {n a : ℕ} {t : X} (hne : n ≠ a)
    (ha : F.avoids a t) (hn : F.avoids n t) (x : X) (hx : ¬ F.avoids n x) :
    F.root (F.shear a t x) = F.root x ∧
      ∀ z ∈ F.kids (F.shear a t x), ¬ F.avoids n z →
        ∃ y ∈ F.kids x, F.shear a t y = z := by
  have hinj := Function.LeftInverse.injective
    (show Function.LeftInverse (F.shear a (-t)) (F.shear a t) from F.shear_left hadd ha)
  refine F.sum_transport (p := fun x => ¬F.avoids n x) (F.endo_shear a t) hinj
    (F.shear_dep hadd ha hn) (fun h hdep hm => hdep (F.kid_support hm h)) ?_ x hx
  intro k hk
  have hkn : k = n := by
    by_contra h
    exact hk (F.sum_avoids_var h)
  subst k
  rw [F.shear_away _ hne, F.vroot]

theorem shear_kid {n a : ℕ} {t x y : X} (hne : n ≠ a) (ha : F.avoids a t)
    (hn : F.avoids n t) (hy : y ∈ F.kids x) (hdep : ¬ F.avoids n y) :
    F.shear a t y ∈ F.kids (F.shear a t x) := by
  have hx : ¬ F.avoids n x := fun hm => hdep (F.kid_support hm hy)
  have hx' := (F.shear_dep hadd ha hn x).mpr hx
  have tr := (F.shear_transport hadd hne (F.sum_avoids_neg hadd ha)
    (F.sum_avoids_neg hadd hn) _ hx').2
  rw [F.shear_left hadd ha] at tr
  obtain ⟨z,hz,h⟩ := tr y hy hdep
  rw [← h, F.shear_right hadd ha]
  exact hz

end
end K1352.Forest
