import K131.Defs

open Equiv
noncomputable section

namespace K131
namespace SeedAux

variable {F : Type} [Field F]

/-- The affine group in its action on the underlying field. -/
def affine (F : Type) [Field F] : PG F where
  carrier := {g | ∃ a b : F, a ≠ 0 ∧ ∀ x, g x = a * x + b}
  one_mem' := ⟨1, 0, one_ne_zero, fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨a, b, ha, hg⟩ ⟨c, d, hc, hh⟩
    refine ⟨a*c, a*d+b, mul_ne_zero ha hc, fun x => ?_⟩
    change g (h x) = _
    rw [hg, hh]
    ring
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    refine ⟨a⁻¹, -(a⁻¹*b), inv_ne_zero ha, fun x => ?_⟩
    change g.symm x = _
    apply g.symm_apply_eq.mpr
    rw [hg]
    calc
      x = (a * a⁻¹) * x - (a * a⁻¹) * b + b := by rw [mul_inv_cancel₀ ha]; ring
      _ = _ := by ring

theorem exists_map (a b : F) (ha : a ≠ 0) :
    ∃ g ∈ affine F, ∀ x, g x = a * x + b := by
  let g : Perm F :=
    { toFun := fun x => a * x + b
      invFun := fun x => a⁻¹ * (x - b)
      left_inv := fun x => by simp [inv_mul_cancel_left₀ ha]
      right_inv := fun x => by simp [mul_inv_cancel_left₀ ha] }
  exact ⟨g, ⟨a, b, ha, fun _ => rfl⟩, fun _ => rfl⟩

theorem two {x y u v : F} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ g ∈ affine F, g x = u ∧ g y = v := by
  let a := (v-u)/(y-x)
  have hyx : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm huv)) hyx
  obtain ⟨g, hg, e⟩ := exists_map a (u-a*x) ha
  refine ⟨g,hg,?_,?_⟩
  · rw [e]
    ring
  · rw [e]
    calc
      _ = a * (y - x) + u := by ring
      _ = v := by rw [show a * (y-x) = v-u from div_mul_cancel₀ _ hyx]; ring

theorem primitive (F : Type) [Field F] : Prim (affine F) := by
  constructor
  · intro x y
    obtain ⟨g, hg, e⟩ := exists_map 1 (y-x) one_ne_zero
    exact ⟨g, hg, by rw [e]; ring⟩
  · rintro r er hr ⟨x, y, hxy, h⟩ u v
    by_cases huv : u = v
    · subst v
      exact er.refl _
    obtain ⟨g, hg, e, f⟩ := two hxy huv
    simpa only [e,f] using hr g hg x y h

theorem zero_orbit (F : Type) [Field F] :
    Orb (stab (affine F) 0) 0 = {0} := by
  ext x
  constructor
  · rintro ⟨g, ⟨_, h⟩, rfl⟩
    exact h
  · rintro (rfl : x = 0)
    exact ⟨1, (stab (affine F) 0).one_mem, rfl⟩

theorem nonzero_orbit {x : F} (hx : x ≠ 0) :
    Orb (stab (affine F) 0) x = {t | t ≠ 0} := by
  ext y
  constructor
  · rintro ⟨g, ⟨_, h⟩, rfl⟩ e
    exact hx (g.injective (e.trans h.symm))
  · intro hy
    obtain ⟨g, hg, e, f⟩ := two (Ne.symm hx) (Ne.symm (show y ≠ 0 from hy))
    exact ⟨g, ⟨hg, e⟩, f⟩

theorem rank_le (F : Type) [Field F] : rk (stab (affine F) 0) ≤ 2 := by
  let O := Orb (stab (affine F) 0)
  let f : Bool → Set.range O := fun b => ⟨O (if b then 1 else 0), _, rfl⟩
  have surj : Function.Surjective f := by
    rintro ⟨_, x, rfl⟩
    by_cases hx : x = 0
    · subst x
      exact ⟨false, rfl⟩
    · refine ⟨true, Subtype.ext ?_⟩
      change Orb (stab (affine F) 0) 1 = Orb (stab (affine F) 0) x
      rw [nonzero_orbit one_ne_zero, nonzero_orbit hx]
  exact (Nat.card_le_card_of_surjective f surj).trans (by simp)

variable [Fintype F]

theorem long (hn : 3 ≤ Fintype.card F) : Long (stab (affine F) 0) 1 := by
  classical
  let H := stab (affine F) 0
  let _ : Fintype (Orb H 1) := Fintype.ofFinite _
  let f : Option (Orb H 1) → F := fun t => Option.elim t 0 Subtype.val
  have surj : Function.Surjective f := by
    intro x
    by_cases hx : x = 0
    · exact ⟨none, hx.symm⟩
    · have hm : x ∈ Orb H 1 := by
        dsimp [H]
        rw [nonzero_orbit one_ne_zero]
        exact hx
      exact ⟨some ⟨x,hm⟩,rfl⟩
  have hw : 1 < wt H 1 := by
    have h := Fintype.card_le_of_surjective f surj
    rw [Fintype.card_option] at h
    rw [wt, Nat.card_eq_fintype_card]
    omega
  refine ⟨1, hw, ?_, trivial⟩
  intro y
  by_cases hy : y = 0
  · subst y
    have h : wt H 0 = 1 := by simp [H,wt,zero_orbit]
    exact h.le.trans hw.le
  · change wt H y ≤ wt H 1
    simp only [wt, H, nonzero_orbit hy, nonzero_orbit one_ne_zero, le_refl]

theorem rich (F : Type) [Field F] [Fintype F] :
    Rich (affine F) (Fintype.card F) := by
  let s := (Fintype.equivFin F).symm
  refine ⟨fun i => ![0,1,s i], ?_⟩
  rintro i j g ⟨a,b,_,hg⟩ h
  have h0 : g 0 = 0 := h 0
  have h1 : g 1 = 1 := h 1
  have h2 : g (s i) = s j := h 2
  have hb : b = 0 := by simpa [hg] using h0
  have ha : a = 1 := by simpa [hg,hb] using h1
  have e : g = 1 := by ext x; simp [hg,ha,hb]
  exact ⟨s.injective (by simpa [e] using h2), e⟩

end SeedAux

theorem seed (q N : ℕ) : ∃ (X : Type) (_ : Fintype X) (G : PG X) (a : X),
    N ≤ Fintype.card X ∧ 3 ≤ Fintype.card X ∧ Prim G ∧
    Long (stab G a) 1 ∧ rk (stab G a) ^ q ≤ Fintype.card X ∧ Rich G (Fintype.card X) := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max (max N 3) (2^q))
  let _ : Fact p.Prime := ⟨hprime⟩
  have hn : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  refine ⟨ZMod p, inferInstance, SeedAux.affine (ZMod p), 0, ?_, hn,
    SeedAux.primitive _, SeedAux.long hn, ?_, SeedAux.rich _⟩
  · rw [ZMod.card]; omega
  · apply (Nat.pow_le_pow_left (SeedAux.rank_le (ZMod p)) q).trans
    rw [ZMod.card]; omega
end K131
