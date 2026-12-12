import Budkin.Types
import Budkin.QVFinite

/-!
The three Sylow types generate a quasivariety in which every element different
from the identity can be separated by a homomorphism to one of four groups
that also embeds in the source. This determines every subquasivariety by
its intersection with that finite list.
-/

namespace Budkin
namespace SylowAux

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The alternating central coordinate makes powers linear. -/
def center (x : H) : F := 2 * x.z - x.x * x.y

def det (x y : H) : F := x.x * y.y - x.y * y.x

theorem center_mul (x y : H) :
    center (x * y) = center x + center y + det x y := by
  simp only [center, det, H.mul_x, H.mul_y, H.mul_z]
  ring

theorem center_one : center 1 = 0 := by simp [center]

theorem det_eq_zero (x y : H) : det x y = 0 ↔ x * y = y * x := by
  constructor
  · intro h
    apply H.ext
    · simp [add_comm]
    · simp [add_comm]
    · simp only [H.mul_z]
      unfold det at h
      linear_combination h
  · intro h
    have he := congrArg H.z h
    simp only [H.mul_z] at he
    unfold det
    linear_combination he

theorem pow_coords (x : H) (n : ℕ) :
    (x ^ n).x = n * x.x ∧ (x ^ n).y = n * x.y ∧
    center (x ^ n) = n * center x := by
  induction n with
  | zero => simp [center_one]
  | succ n ih =>
    simp only [pow_succ, H.mul_x, H.mul_y, center_mul, det, ih.1, ih.2.1, ih.2.2,
      Nat.cast_succ]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The collected expression for the element t on two chosen generators. -/
def word {A : Type} [Group A] (u v : A) (t : H) : A :=
  v ^ t.y.val * u ^ t.x.val * (u⁻¹ * v⁻¹ * u * v) ^ t.z.val

theorem map_word {A B : Type} [Group A] [Group B] (f : A →* B) (u v : A) (t : H) :
    f (word u v t) = word (f u) (f v) t := by
  simp only [word, map_mul, map_pow, map_inv]

theorem word_one {A : Type} [Group A] (t : H) : word (1 : A) 1 t = 1 := by
  simp [word]

theorem comm_coords (x y : H) :
    x⁻¹ * y⁻¹ * x * y = (⟨0, 0, det x y⟩ : H) := by
  have hi (a : H) : a⁻¹ = H.mk (-a.x) (-a.y) (-a.z + a.x*a.y) := rfl
  rw [hi, hi]
  apply H.ext <;> simp only [det, H.mul_x, H.mul_y, H.mul_z] <;> ring

theorem word_coords (u v t : H) :
    (word u v t).x = t.x * u.x + t.y * v.x ∧
    (word u v t).y = t.x * u.y + t.y * v.y ∧
    center (word u v t) = t.x * center u + t.y * center v + center t * det u v := by
  rw [word, comm_coords]
  have hw := pow_coords ⟨0, 0, det u v⟩ t.z.val
  have hu := pow_coords u t.x.val
  have hv := pow_coords v t.y.val
  unfold det at hw
  simp only [H.mul_x, H.mul_y, center_mul, det, hw.1, hw.2.1, hw.2.2,
    hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2, ZMod.natCast_zmod_val]
  unfold center
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem center_ext {x y : H} (hx : x.x = y.x) (hy : x.y = y.y)
    (hz : center x = center y) : x = y := by
  apply H.ext hx hy
  simp only [center, hx, hy] at hz
  exact mul_left_cancel₀ (by decide : (2 : F) ≠ 0) (sub_left_inj.mp hz)

theorem word_mul (u v t s : H) :
    word u v (t * s) = word u v t * word u v s := by
  have ht := word_coords u v t
  have hs := word_coords u v s
  have hts := word_coords u v (t*s)
  apply center_ext
  · simp only [hts.1, ht.1, hs.1, H.mul_x, H.mul_y]
    ring
  · simp only [hts.2.1, ht.2.1, hs.2.1, H.mul_x, H.mul_y]
    ring
  · simp only [hts.2.2, ht.2.2, hs.2.2, H.mul_x, H.mul_y, center_mul]
    simp only [det, ht.1, ht.2.1, hs.1, hs.2.1]
    ring

theorem word_inj (u v : H) (hne : u * v ≠ v * u) (t : H)
    (h : word u v t = 1) : t = 1 := by
  have hd : det u v ≠ 0 := mt (det_eq_zero u v).mp hne
  obtain ⟨hx, hy, hz⟩ := word_coords u v t
  rw [h, H.one_x] at hx
  rw [h, H.one_y] at hy
  rw [h, center_one] at hz
  have ha : t.x = 0 := by
    apply (mul_eq_zero.mp (show t.x * det u v = 0 from ?_)).resolve_right hd
    unfold det
    linear_combination v.y * hx.symm - v.x * hy.symm
  have hb : t.y = 0 := by
    apply (mul_eq_zero.mp (show t.y * det u v = 0 from ?_)).resolve_right hd
    unfold det
    linear_combination u.x * hy.symm - u.y * hx.symm
  rw [ha, hb, zero_mul, zero_mul, zero_add, zero_add] at hz
  exact center_ext ha hb ((mul_eq_zero.mp hz.symm).resolve_right hd |>.trans center_one.symm)

abbrev Cyc (p : ℕ) := Multiplicative (ZMod p)

variable {A : Type} [Group A]

theorem cyclic_emb {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    (a : A) (hp : a ^ p = 1) (ha : a ≠ 1) :
    ∃ g : Cyc p →* A, Function.Injective g := by
  have ho : orderOf a = p := orderOf_eq_prime hp ha
  let g : Cyc p →* A := MonoidHom.mk' (fun m => a ^ m.toAdd.val) (by
    intro m n
    change a ^ (m.toAdd + n.toAdd).val = a ^ m.toAdd.val * a ^ n.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    have he := pow_mod_orderOf a (m.toAdd.val + n.toAdd.val)
    rw [ho] at he
    exact he)
  refine ⟨g, (injective_iff_map_eq_one g).mpr ?_⟩
  intro m hm
  have hd : orderOf a ∣ m.toAdd.val := orderOf_dvd_of_pow_eq_one hm
  rw [ho] at hd
  apply Multiplicative.toAdd.injective
  exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _))

/-- On an abelian image all three coordinates x, y, 2z − xy are additive. -/
theorem detect_ab (f : A →* H) (hc : ∀ u v, f u * f v = f v * f u)
    (x : A) (hx : f x ≠ 1) : ∃ g : A →* Cyc 5, g x ≠ 1 := by
  let X : A →* Cyc 5 := MonoidHom.mk' (fun w => Multiplicative.ofAdd (f w).x)
    (by intro u v; rw [map_mul, H.mul_x]; rfl)
  let Y : A →* Cyc 5 := MonoidHom.mk' (fun w => Multiplicative.ofAdd (f w).y)
    (by intro u v; rw [map_mul, H.mul_y]; rfl)
  let Z : A →* Cyc 5 := MonoidHom.mk' (fun w => Multiplicative.ofAdd (center (f w)))
    (by
      intro u v
      rw [map_mul, center_mul, (det_eq_zero _ _).mpr (hc u v), add_zero]
      rfl)
  by_contra! hn
  have hx' : (f x).x = 0 := hn X
  have hy' : (f x).y = 0 := hn Y
  have hz' : center (f x) = 0 := hn Z
  exact hx (center_ext hx' hy' (hz'.trans center_one.symm))

def Residual (A : Type) [Group A] : Prop :=
  ∀ x : A, x ≠ 1 → (∃ f : A →* H, f x ≠ 1) ∨
    (∃ f : A →* Cyc 3, f x ≠ 1) ∨ (∃ f : A →* Cyc 11, f x ≠ 1)

theorem Residual.eq (hr : Residual A) {x y : A}
    (hH : ∀ f : A →* H, f x = f y)
    (h3 : ∀ f : A →* Cyc 3, f x = f y)
    (h11 : ∀ f : A →* Cyc 11, f x = f y) : x = y := by
  by_contra hn
  rcases hr (x * y⁻¹) (mt mul_inv_eq_one.mp hn) with ⟨f,hf⟩ | ⟨f,hf⟩ | ⟨f,hf⟩
  · exact hf (by rw [map_mul, map_inv, hH, mul_inv_cancel])
  · exact hf (by rw [map_mul, map_inv, h3, mul_inv_cancel])
  · exact hf (by rw [map_mul, map_inv, h11, mul_inv_cancel])

theorem cyc_pow (p : ℕ) (a : Cyc p) : a ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]

theorem Residual.exponent (hr : Residual A) (a : A) : a ^ 165 = 1 := by
  apply hr.eq
  · intro f
    rw [map_pow, map_one, show 165 = 5 * 33 from rfl, pow_mul, hpow, one_pow]
  · intro f
    rw [map_pow, map_one, show 165 = 3 * 55 from rfl, pow_mul, cyc_pow, one_pow]
  · intro f
    rw [map_pow, map_one, show 165 = 11 * 15 from rfl, pow_mul, cyc_pow, one_pow]

theorem Residual.cyclic (hr : Residual A) {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    (f : A →* Cyc p) (x : A) (hx : f x ≠ 1)
    (k b c : ℕ)
    (hm : k * p = 165 * b) (hk : k = p * c + 1) :
    ∃ g : Cyc p →* A, Function.Injective g := by
  apply cyclic_emb (x ^ k)
  · rw [← pow_mul, hm, pow_mul, hr.exponent, one_pow]
  · intro h
    have he := congrArg f h
    rw [map_pow, map_one, hk, pow_succ, pow_mul, cyc_pow, one_pow, one_mul] at he
    exact hx he

/-- Raising to the 66th power kills the 3- and 11-components and fixes
the image in H. Every projection then verifies the multiplication law. -/
theorem Residual.heisenberg (hr : Residual A) (f : A →* H) (u v : A)
    (hne : f u * f v ≠ f v * f u) :
    ∃ g : H →* A, Function.Injective g := by
  have hu (a : A) : f (a ^ 66) = f a := by
    rw [map_pow, show 66 = 5 * 13 + 1 from rfl, pow_succ, pow_mul, hpow, one_pow, one_mul]
  have h3 (g : A →* Cyc 3) (a : A) : g (a ^ 66) = 1 := by
    rw [map_pow, show 66 = 3 * 22 from rfl, pow_mul, cyc_pow, one_pow]
  have h11 (g : A →* Cyc 11) (a : A) : g (a ^ 66) = 1 := by
    rw [map_pow, show 66 = 11 * 6 from rfl, pow_mul, cyc_pow, one_pow]
  let g : H →* A := MonoidHom.mk' (word (u ^ 66) (v ^ 66)) (by
    intro t s
    apply hr.eq
    · intro k
      rw [map_mul, map_word, map_word, map_word, word_mul]
    · intro k
      simp only [map_mul, map_word, h3, word_one, one_mul]
    · intro k
      simp only [map_mul, map_word, h11, word_one, one_mul])
  refine ⟨g, (injective_iff_map_eq_one g).mpr ?_⟩
  intro t ht
  change word (u ^ 66) (v ^ 66) t = 1 at ht
  have he := congrArg f ht
  rw [map_one, map_word, hu, hu] at he
  exact word_inj _ _ hne _ he

def generators : Cl := {GrpCat.of H, GrpCat.of (Cyc 3), GrpCat.of (Cyc 11)}

def four : Cl := insert (GrpCat.of (Cyc 5)) generators

theorem generators_finite : generators.Finite :=
  ((Set.finite_singleton _).insert _).insert _

theorem four_finite : four.Finite := generators_finite.insert _

theorem detect_four (hr : Residual A) (x : A) (hx : x ≠ 1) :
    ∃ B ∈ four, (∃ g : B →* A, Function.Injective g) ∧ (∃ f : A →* B, f x ≠ 1) := by
  rcases hr x hx with ⟨f,hf⟩ | ⟨f,hf⟩ | ⟨f,hf⟩
  · by_cases hc : ∀ u v, f u * f v = f v * f u
    · obtain ⟨g,hg⟩ := detect_ab f hc x hf
      exact ⟨GrpCat.of (Cyc 5), by simp [four],
        hr.cyclic g x hg 66 2 13 rfl rfl, g, hg⟩
    · push Not at hc
      obtain ⟨u,v,hne⟩ := hc
      exact ⟨GrpCat.of H, by simp [four, generators], hr.heisenberg f u v hne, f, hf⟩
  · exact ⟨GrpCat.of (Cyc 3), by simp [four, generators],
      hr.cyclic f x hf 55 1 18 rfl rfl, f, hf⟩
  · exact ⟨GrpCat.of (Cyc 11), by simp [four, generators],
      hr.cyclic f x hf 45 3 4 rfl rfl, f, hf⟩

theorem residual_of_mem (ha : GrpCat.of A ∈ q generators) : Residual A := by
  have hf : ∀ B ∈ generators, Finite B := by
    intro B hb
    simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl
    · exact (inferInstance : Finite H)
    · exact (inferInstance : Finite (Cyc 3))
    · exact (inferInstance : Finite (Cyc 11))
  intro x hx
  obtain ⟨B,hB,h⟩ := sep_of_q_finite_generators generators_finite hf ha x hx
  simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hB with rfl | rfl | rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Each subquasivariety is generated by those of the four groups it contains. -/
theorem classify {S : Cl} (hS : S ∈ subs generators) : q (four ∩ S) = S := by
  obtain ⟨hs,hsub⟩ := hS
  apply Set.Subset.antisymm
  · exact (q_mono Set.inter_subset_right).trans hs.subset
  · intro A ha
    have hr : Residual A := residual_of_mem (hsub ha)
    refine q_sep (A := A) ?_
    intro x hx
    obtain ⟨B,hB,⟨g,hg⟩,hf⟩ := detect_four hr x hx
    have hb : B ∈ S := by
      rw [← hs]
      exact q_of_injective g hg (sub_q _ ha)
    exact ⟨B, ⟨hB,hb⟩, hf⟩

end SylowAux

open SylowAux

/-- Finiteness of the lattice generated by the three Sylow types. -/
theorem small :
    (subs ({GrpCat.of H, GrpCat.of (Multiplicative (ZMod 3)),
      GrpCat.of (Multiplicative (ZMod 11))} : Cl)).Finite := by
  apply (four_finite.powerset.image q).subset
  intro S hS
  exact ⟨four ∩ S, Set.mem_powerset Set.inter_subset_left, classify hS⟩

end Budkin
