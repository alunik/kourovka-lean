import K1169.Basic

set_option autoImplicit false
namespace K1169
open Equiv
universe u
variable {X : Type u} {a : X} {e : Set X} {L : Set (Perm X)} {g l : Perm X}

/-- Every point lies in some translate of e through a, supplied by L. -/
def cover (a : X) (e : Set X) (L : Set (Perm X)) : Prop :=
  ∀ x, ∃ h ∈ L, h⁻¹ a ∈ e ∧ h⁻¹ x ∈ e

def good (a : X) (e : Set X) (L : Set (Perm X)) (g : Perm X) : Prop :=
  ∀ f ∈ L, f⁻¹ a ∈ e → meets e (f⁻¹ * g) → f⁻¹ * g ∈ L

theorem good_one (hi : ∀ t ∈ L, t⁻¹ ∈ L) : good a e L 1 := by
  intro f hf _ _
  rw [mul_one]
  exact hi f hf

/-- The shared vertex of g e and g l e gives one bridge h through a.
Every other permissible bridge f meets h at a. -/
theorem good_step (hi : ∀ t ∈ L, t⁻¹ ∈ L) (hc : cover a e L)
    (ht : test e L) (hg : good a e L g) (hl : l ∈ L) (hm : meets e l) :
    good a e L (g * l) := by
  obtain ⟨x, hx, hlx⟩ := hm
  obtain ⟨h, hh, ha, hy⟩ := hc (g (l x))
  have hg' := hg h hh ha ⟨l x, hlx, hy⟩
  have hl' := ht _ hg' l hl ⟨x, hx, hy⟩
  rw [mul_assoc] at hl'
  intro f hf hfa hfg
  have hfh : meets e (f⁻¹ * h) := by
    obtain ⟨y, he, hya⟩ := mem_inv ha
    exact ⟨y, he, by rw [mul_at, hya]; exact hfa⟩
  have hf' := ht _ (hi f hf) _ hh hfh
  have eq : f⁻¹ * h * (h⁻¹ * (g * l)) = f⁻¹ * (g * l) := by
    rw [mul_assoc, mul_inv_cancel_left]
  rw [← eq] at hfg ⊢
  exact ht _ hf' _ hl' hfg

theorem good.short (hg : good a e L g) (ha : a ∈ e) (h1 : (1 : Perm X) ∈ L)
    (hm : meets e g) : g ∈ L := by
  have eq : (1 : Perm X)⁻¹ * g = g := by rw [inv_one, one_mul]
  rw [← eq] at hm ⊢
  exact hg 1 h1 (by rw [inv_one]; exact ha) hm

theorem good.factor (hg : good a e L g) (ha : a ∈ e) (hc : cover a e L) :
    g ∈ square L := by
  obtain ⟨h, hh, h₀, h₁⟩ := hc (g a)
  exact ⟨h, hh, h⁻¹ * g, hg h hh h₀ ⟨a, ha, h₁⟩, mul_inv_cancel_left h g⟩

theorem completeSquare (ha : a ∈ e) (h1 : (1 : Perm X) ∈ L)
    (hi : ∀ t ∈ L, t⁻¹ ∈ L) (hm : ∀ t ∈ L, meets e t)
    (hc : cover a e L) (ht : test e L) :
    ∃ G : Subgroup (Perm X), realizes G L ∧ (∀ g, g ∈ L ↔ g ∈ G ∧ meets e g) := by
  have step {g l : Perm X} (hg : good a e L g) (hl : l ∈ L) : good a e L (g * l) :=
    good_step hi hc ht hg hl (hm _ hl)
  have small {l : Perm X} (hl : l ∈ L) : good a e L l := by
    simpa only [one_mul] using step (good_one hi) hl
  have twice {g : Perm X} (hg : g ∈ square L) : good a e L g := by
    obtain ⟨u, hu, v, hv, rfl⟩ := hg
    exact step (small hu) hv
  let G : Subgroup (Perm X) := {
    carrier := square L
    one_mem' := ⟨1, h1, 1, h1, one_mul 1⟩
    mul_mem' := by
      rintro g _ hg ⟨u, hu, v, hv, rfl⟩
      rw [← mul_assoc]
      exact (step (step (twice hg) hu) hv).factor ha hc
    inv_mem' := by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact ⟨v⁻¹, hi _ hv, u⁻¹, hi _ hu, (mul_inv_rev u v).symm⟩ }
  refine ⟨G, fun _ => Iff.rfl, fun g => ⟨fun hg => ⟨?_, hm _ hg⟩, ?_⟩⟩
  · exact (small hg).factor ha hc
  · exact fun h => (twice h.1).short ha h1 h.2

end K1169
