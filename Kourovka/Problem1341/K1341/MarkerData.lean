import K1341.Central
import K1341.Reflect
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Ring

/-! A subgroup of the ultrapower specified by three conditions on representatives. -/

namespace K1341.Marker

open FreeGroup (of)
open Filter

def replaceB (d : F) : F →* F :=
  FreeGroup.lift fun j => if j = 1 then of 1 * d else of j

@[simp] theorem replaceB_of (d : F) (j : ℕ) :
    replaceB d (of j) = if j = 1 then of 1 * d else of j :=
  FreeGroup.lift_apply_of

@[simp] theorem replaceB_tail (d : F) (i : ℕ) (m : ℤ) :
    replaceB d (tail i m) = tail i m := by
  simp [tail]

theorem wordCentral (i : ℕ) (m : ℤ) (g : F)
    (h : g * word i m = word i m * g) : ∃ z : ℤ, g = word i m ^ z := by
  have hinv : (replaceB (tail i m)).comp (replaceB (tail i m)⁻¹) = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro j
    by_cases hj : j = 1 <;> simp [hj]
  have h' := congrArg (replaceB (tail i m)⁻¹) h
  simp [word] at h'
  obtain ⟨z,hz⟩ := genCentral 1 _ h'
  refine ⟨z, ?_⟩
  calc
    g = ((replaceB (tail i m)).comp (replaceB (tail i m)⁻¹)) g := by rw [hinv]; rfl
    _ = _ := by simp [hz, word]

def exponentHom (i : ℕ) : F →* Multiplicative ℤ :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then 1 else 0)

def exponent (i : ℕ) (g : F) : ℤ := (exponentHom i g).toAdd

@[simp] theorem exponent_mul (i : ℕ) (g h : F) :
    exponent i (g * h) = exponent i g + exponent i h := by simp [exponent]

@[simp] theorem exponent_inv (i : ℕ) (g : F) :
    exponent i g⁻¹ = -exponent i g := by simp [exponent]

@[simp] theorem exponent_pow (i : ℕ) (g : F) (k : ℕ) :
    exponent i (g ^ k) = (k : ℤ) * exponent i g := by simp [exponent]

@[simp] theorem exponent_zpow (i : ℕ) (g : F) (m : ℤ) :
    exponent i (g ^ m) = m * exponent i g := by simp [exponent]

@[simp] theorem exponent_of (i j : ℕ) :
    exponent i (of j) = if j = i then 1 else 0 := by simp [exponent, exponentHom]

@[simp] theorem exponentA_word (i : ℕ) (m : ℤ) : exponent 0 (word i m) = 0 := by
  simp [word, tail]

@[simp] theorem exponentB_word (i : ℕ) (m : ℤ) : exponent 1 (word i m) = 1 := by
  simp [word, tail]

noncomputable section

abbrev filt := (Filter.hyperfilter ℕ).toFilter
abbrev Ambient := Germ filt F

structure Good (S : ℕ → Set ℤ) (f : ℕ → F) : Prop where
  a : ∃ u : ℤ, ∀ k, exponent 0 (f k) = u
  b : ∃ u v : ℤ, ∀ k, exponent 1 (f k) = u + 2 * (k : ℤ) * v
  tests : ∀ i m, m ∉ S i → ∃ p : Perm, ∀ k, test i m (f k) = p

variable {S : ℕ → Set ℤ} {f g : ℕ → F}

theorem good_const (S : ℕ → Set ℤ) (x : F) : Good S (fun _ => x) where
  a := ⟨_, fun _ => rfl⟩
  b := ⟨exponent 1 x, 0, by simp⟩
  tests i m _ := ⟨_, fun _ => rfl⟩

theorem Good.mul (hf : Good S f) (hg : Good S g) : Good S (f * g) where
  a := by
    obtain ⟨u,hu⟩ := hf.a
    obtain ⟨v,hv⟩ := hg.a
    exact ⟨u + v, fun k => by simp [hu,hv]⟩
  b := by
    obtain ⟨u,v,h⟩ := hf.b
    obtain ⟨u',v',h'⟩ := hg.b
    refine ⟨u + u', v + v', fun k => ?_⟩
    simp only [Pi.mul_apply, exponent_mul, h, h']
    ring
  tests i m hm := by
    obtain ⟨p,hp⟩ := hf.tests i m hm
    obtain ⟨q,hq⟩ := hg.tests i m hm
    exact ⟨p * q, fun k => by simp [hp,hq]⟩

theorem Good.inv (hf : Good S f) : Good S f⁻¹ where
  a := by
    obtain ⟨u,hu⟩ := hf.a
    exact ⟨-u, fun k => by simp [hu]⟩
  b := by
    obtain ⟨u,v,h⟩ := hf.b
    refine ⟨-u, -v, fun k => ?_⟩
    simp only [Pi.inv_apply, exponent_inv, h]
    ring
  tests i m hm := by
    obtain ⟨p,hp⟩ := hf.tests i m hm
    exact ⟨p⁻¹, fun k => by simp [hp]⟩

def subgroup (S : ℕ → Set ℤ) : Subgroup Ambient where
  carrier := {x | ∃ f : ℕ → F, Good S f ∧ x = Germ.ofFun f}
  one_mem' := ⟨_, good_const S 1, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  inv_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f⁻¹, hf.inv, rfl⟩

def diag (S : ℕ → Set ℤ) : F →* subgroup S where
  toFun x := ⟨Germ.const x, _, good_const S x, rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def markedSeq (i : ℕ) (m : ℤ) (k : ℕ) : F := word i m ^ (2 * k)

theorem good_marked {i : ℕ} {m : ℤ} (hm : m ∈ S i) : Good S (markedSeq i m) where
  a := ⟨0, by simp [markedSeq]⟩
  b := ⟨0, 1, by simp [markedSeq]⟩
  tests j n hn := by
    have h : i = j → m ≠ n := by
      rintro rfl rfl
      exact hn hm
    refine ⟨1, fun k => ?_⟩
    rw [markedSeq, map_pow, pow_mul, test_miss j n i m h, one_pow]

def marked {i : ℕ} {m : ℤ} (hm : m ∈ S i) : subgroup S :=
  ⟨Germ.ofFun (markedSeq i m), _, good_marked hm, rfl⟩

end

end K1341.Marker
