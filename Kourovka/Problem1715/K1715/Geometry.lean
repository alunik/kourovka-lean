import K1715.Base

namespace K1715
open MvPolynomial
variable {n : ℕ}

theorem hom_ext_int {A : Type} [CommRing A] {p q : Poly n →+* A}
    (h : ∀ i, p (X i) = q (X i)) : p = q :=
  MvPolynomial.ringHom_ext' (RingHom.ext_int ..) h

theorem aut_ext {p q : Aut n} (h : ∀ i, p (X i) = q (X i)) : p = q :=
  RingEquiv.ext fun x => DFunLike.congr_fun (hom_ext_int (p := p.toRingHom)
    (q := q.toRingHom) h) x

@[simp] theorem subst_var (a : Vec n) (i : Fin n) : subst a (X i) = denote (a i) :=
  eval₂Hom_X' ..

def vars (n : ℕ) : Vec n := fun i => [(1, [i])]

@[simp] theorem denote_vars (i : Fin n) : denote (vars n i) = X i := by
  simp [vars, denote]

abbrev Point (n j : ℕ) := Fin n → ZMod (j+2)

noncomputable def probe (j : ℕ) (g : Aut n) (z : Point n j) : Point n j :=
  fun i => eval₂Hom (Int.castRingHom _) z (g (X i))

@[simp] theorem probe_one (j : ℕ) : probe j (1 : Aut n) = id := by
  funext z i
  simp [probe]

theorem probe_mul (j : ℕ) (g h : Aut n) :
    probe j (g * h) = probe j h ∘ probe j g := by
  funext z i
  have e : (eval₂Hom (Int.castRingHom _) z).comp g.toRingHom =
      eval₂Hom (Int.castRingHom _) (probe j g z) := by
    apply hom_ext_int
    intro u
    rw [eval₂Hom_X']
    rfl
  exact DFunLike.congr_fun e (h (X i))

theorem probe_match (j : ℕ) {g h : Aut n} (e : probe j g = probe j h) :
    probe j (g⁻¹ * h) = id := by
  rw [probe_mul, ← e, ← probe_mul, inv_mul_cancel, probe_one]

theorem eq_of_all_residues {a b : ℤ}
    (h : ∀ j : ℕ, (a : ZMod (j+2)) = (b : ZMod (j+2))) : a = b := by
  have h0 (j : ℕ) : (j+2) ∣ (a-b).natAbs := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) (j+2)).mp
      (by rw [Int.cast_sub, h j, sub_self])
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr e
  by_contra ne
  have pos : 0 < (a-b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)
  exact (by omega : ¬ (a-b).natAbs + 2 ≤ (a-b).natAbs) (Nat.le_of_dvd pos (h0 _))

theorem probe_sep (g : Aut n) (h : ∀ j, probe j g = id) : g = 1 := by
  apply aut_ext
  intro i
  apply MvPolynomial.funext
  intro x
  rw [RingAut.one_apply, eval_X]
  apply eq_of_all_residues
  intro j
  let z : Point n j := fun k => (x k : ZMod (j+2))
  have e : (Int.castRingHom (ZMod (j+2))).comp (eval x) =
      eval₂Hom (Int.castRingHom _) z := by
    apply hom_ext_int
    intro k
    rw [eval₂Hom_X', RingHom.comp_apply, eval_X]
    rfl
  exact (DFunLike.congr_fun e (g (X i))).trans (congrFun (congrFun (h j) z) i)

end K1715
