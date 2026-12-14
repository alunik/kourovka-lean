import K814.Powers

namespace K814
variable {G H : Type} [Group G] [Group H] {u : G → ℕ} {w : H → ℕ} {n : ℕ}
  {r : G → G → Prop} {s : H → H → Prop}
  {X J : Type} {v : J → X → ℚ}

/-- Peel off occupied levels in descending order. A homomorphism with a given
effect on one jump has that same linear term on its full coordinate function,
up to a polynomial in strictly higher coordinates. -/
theorem strip (sr : ISeries r) (hu : Indexing r n u) (hw : Indexing s n w)
    (B : Chart u) (C : Chart w) (f : G →* H)
    (i : ℕ) (a : ℚ) (ha : ∀ x, u x ≤ i → (C.c (f x) i : ℚ) = a * (B.c x i : ℚ))
    (x : X → G) (hx : ∀ j, i < j → Pol v (fun t => (B.c (x t) j : ℚ)))
    (hf : ∀ z, w (f z) = u z) :
    Pol v (fun t => (C.c (f (x t)) i : ℚ) - a * (B.c (x t) i : ℚ)) := by
  suffices aux : ∀ k (y : X → G), (∀ t, u (y t) ≤ k) →
      (∀ j, i < j → Pol v (fun t => (B.c (y t) j : ℚ))) →
      (∀ j, i < j → Pol v (fun t => (C.c (f (y t)) j : ℚ))) ∧
      Pol v (fun t => (C.c (f (y t)) i : ℚ) - a * (B.c (y t) i : ℚ)) from
    (aux n x (fun _ => hu.bounded _) hx).2
  have small (y : X → G) (hy : ∀ t, u (y t) ≤ i) :
      (∀ j, i < j → Pol v (fun t => (C.c (f (y t)) j : ℚ))) ∧
      Pol v (fun t => (C.c (f (y t)) i : ℚ) - a * (B.c (y t) i : ℚ)) := by
    constructor
    · intro j hj
      have h (t : X) := C.above (f (y t)) j (by rw [hf]; exact lt_of_le_of_lt (hy t) hj)
      simp only [h,Int.cast_zero]; exact Pol.const _
    · simp only [fun t => ha (y t) (hy t),sub_self]; exact Pol.const _
  intro k
  induction k with
  | zero =>
    intro y hy _
    exact small y fun t => le_trans (hy t) (Nat.zero_le _)
  | succ k ih =>
    intro y hy hpol
    by_cases hki : k+1 ≤ i
    · exact small y fun t => le_trans (hy t) hki
    by_cases hact : Active u (k+1)
    · obtain ⟨g,hg,hgc⟩ := B.basis hact ((hu.zero 1).mpr rfl)
      let m := fun t => B.c (y t) (k+1)
      let b := fun t => g ^ m t
      let z := fun t => g ^ (-(m t)) * y t
      have hm : Pol v (fun t => (m t : ℚ)) := hpol (k+1) (by omega)
      have hn : Pol v (fun t => ((-(m t) : ℤ) : ℚ)) := by simpa only [Int.cast_neg] using hm.neg
      have hz (t : X) : u (z t) ≤ k := by
        have hg' : u (g ^ (-m t)) ≤ k+1 := (hu.pow_le sr _ _).trans hg.le
        have h₁ : u (z t) ≤ k+1 := hu.mul_le sr _ _ hg' (hy t)
        have h₂ : B.c (z t) (k+1) = 0 := by
          unfold z
          rw [B.sum _ _ _ (Or.inl hg'),B.zcoord g hg.le,hgc]
          simp [m]
        have h₃ : u (z t) ≠ k+1 := by
          intro e
          have ne : z t ≠ 1 := fun he => by rw [(hu.zero _).mpr he] at e; omega
          exact B.lead _ ne (e.symm ▸ h₂)
        omega
      have hz' (j : ℕ) (hj : i < j) : Pol v (fun t => (B.c (z t) j : ℚ)) :=
        B.pol_mul (fun t => g ^ (-(m t))) y j (fun l _ => B.pow_pol hu g _ hn l)
          (fun l h => hpol l (lt_of_lt_of_le hj h))
      obtain ⟨high,low⟩ := ih z hz hz'
      have bp (j : ℕ) : Pol v (fun t => (B.c (b t) j : ℚ)) := B.pow_pol hu g m hm j
      have fp (j : ℕ) : Pol v (fun t => (C.c (f (b t)) j : ℚ)) := by
        simp only [b,map_zpow]
        exact C.pow_pol hw (f g) m hm j
      have decomp (t : X) : b t * z t = y t := by simp [b,z]
      have fdecomp (t : X) : f (b t) * f (z t) = f (y t) := by rw [← map_mul,decomp]
      refine ⟨?_,?_⟩
      · intro j hj
        simp only [← fdecomp]
        exact C.pol_mul (fun t => f (b t)) (fun t => f (z t)) j (fun l _ => fp l)
          (fun l h => high l (lt_of_lt_of_le hj h))
      · have q := C.corr v (fun t => f (b t)) (fun t => f (z t)) i (fun j _ => fp j) high
        have p := B.corr v b z i (fun j _ => bp j) hz'
        have hh := ((q.add (fp i)).add low).sub ((Pol.const a).mul (p.add (bp i)))
        simp only [fdecomp,decomp] at hh
        convert hh using 1
        funext t
        ring
    · apply ih y _ hpol
      intro t
      have ne : u (y t) ≠ k + 1 := fun h => hact ⟨Nat.succ_ne_zero _,y t,h⟩
      specialize hy t
      omega
end K814
