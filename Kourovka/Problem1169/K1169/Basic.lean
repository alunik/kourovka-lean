import K1169.Defs

set_option autoImplicit false
namespace K1169
open Equiv
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {a b c x y : X} {e p q : Set X}

theorem left (a b : X) : a ∈ edge a b := Or.inl rfl
theorem right (a b : X) : b ∈ edge a b := Or.inr rfl

theorem flipEdge (a b : X) : edge a b = edge b a := by
  ext x
  exact or_comm

theorem triple.first (h : triple a b c) : c ≠ a := fun hc => h.2 (Or.inl hc)
theorem triple.second (h : triple a b c) : c ≠ b := fun hc => h.2 (Or.inr hc)
theorem triple.swap (h : triple a b c) : triple b a c :=
  ⟨h.1.symm, by rw [flipEdge]; exact h.2⟩
theorem triple.cycle (h : triple a b c) : triple b c a := by
  refine ⟨h.second.symm, ?_⟩
  rintro (ha|ha)
  · exact h.1 ha
  · exact h.first ha.symm

theorem carries.id (e : Set X) : carries (1 : Perm X) e e := fun _ => Iff.rfl

theorem carries.comp {f : X ≃ Y} {g : Y ≃ Z} {s : Set Y} {t : Set Z}
    (hg : carries g s t) (hf : carries f e s) : carries (f.trans g) e t :=
  fun x => (hg (f x)).trans (hf x)

theorem carries.mul {g h : Perm X} (hg : carries g p q) (hh : carries h e p) :
    carries (g * h) e q := hg.comp hh

theorem carries.symm {g : X ≃ Y} {t : Set Y} (hg : carries g e t) :
    carries g.symm t e := by
  intro y
  rw [← hg, apply_symm_apply]

theorem carries.inv {g : Perm X} (hg : carries g e p) : carries g⁻¹ p e := hg.symm

theorem carries.toEdge {f : X ≃ Y} {u v : Y} (ha : f a = u) (hb : f b = v) :
    carries f (edge a b) (edge u v) := by
  intro z
  change (f z = u ∨ f z = v) ↔ (z = a ∨ z = b)
  rw [← ha, ← hb, f.injective.eq_iff, f.injective.eq_iff]

theorem carries.casesPair {f : X ≃ Y} {u v : Y} (hf : carries f (edge a b) (edge u v))
    (hab : a ≠ b) : (f a = u ∧ f b = v) ∨ (f a = v ∧ f b = u) := by
  have hne := f.injective.ne hab
  rcases (hf a).mpr (left a b) with ha|ha <;> rcases (hf b).mpr (right a b) with hb|hb
  · exact (hne (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact (hne (ha.trans hb.symm)).elim

theorem mem_inv {f : Perm X} {x : X} (h : f⁻¹ x ∈ e) :
    ∃ y ∈ e, f y = x := ⟨_, h, f.apply_symm_apply x⟩

theorem back {f g : Perm X} {z : X} (h : carries f e p) (hz : g z ∈ p) :
    f⁻¹ (g z) ∈ e := (h.inv _).mpr hz

theorem inv_at {g : Perm X} (h : g x = y) : g⁻¹ y = x :=
  h ▸ g.symm_apply_apply x

theorem mul_at (g f : Perm X) (z : X) : (g * f) z = g (f z) := rfl

theorem conj_at (f : X ≃ Y) (g : Perm X) (z : X) :
    (f.symm.trans (g.trans f)) (f z) = f (g z) := by simp

end K1169
