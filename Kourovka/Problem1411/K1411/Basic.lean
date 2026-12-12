import Mathlib

noncomputable section
namespace K1411
open Polynomial Matrix
abbrev SL₂ (A : Type) [CommRing A] := Matrix.SpecialLinearGroup (Fin 2) A
abbrev D := Polynomial ℚ
abbrev R := Polynomial D
abbrev K := FractionRing D
abbrev G := SL₂ R
abbrev P := SL₂ (Polynomial K)
abbrev V := ℕ →₀ ℤ

def up {A : Type} [CommRing A] (u : A) : SL₂ A :=
  ⟨!![1, u; 0, 1], by simp [Matrix.det_fin_two]⟩
def lo {A : Type} [CommRing A] (u : A) : SL₂ A :=
  ⟨!![1, 0; u, 1], by simp [Matrix.det_fin_two]⟩
def elementary (A : Type) [CommRing A] : Subgroup (SL₂ A) :=
  Subgroup.closure (Set.range up ∪ Set.range lo)

abbrev smap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : SL₂ A →* SL₂ B :=
  Matrix.SpecialLinearGroup.map f
def spec : G →* SL₂ D := smap (Polynomial.evalRingHom 0)
def emb : G →* P := smap (Polynomial.mapRingHom (algebraMap D K))
def consts : Subgroup P := (smap (Polynomial.C : K →+* Polynomial K)).range
def Utri (g : P) : Prop := g 1 0 = 0
def mark (n : ℕ) : Polynomial K :=
  Polynomial.C ((algebraMap D K (Polynomial.X : D))⁻¹) ^ 2 * Polynomial.X ^ (n+1)
def tilt (n : ℕ) : Polynomial K :=
  -mark n + Polynomial.C ((algebraMap D K (Polynomial.X : D))⁻¹) * (Polynomial.X ^ (n+1)) ^ 2
def Tagged (g : P) (n : ℕ) : Prop :=
  ∃ a : G, ∃ b : P, b ∈ consts ∧ Utri b ∧ g = emb a * up (mark n) * b

end K1411
