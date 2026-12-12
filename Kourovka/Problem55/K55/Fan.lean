import K55.Rotation

/-! The simultaneous three-ray argument for the two orders of a Laurent variable.
Every occurrence in ι has multiplicity one. Repeating an entry accounts for its
dimension. A sign +1 means the order at zero and -1 the order at infinity. -/

set_option autoImplicit false
open Filter Finset
namespace K55

def ray (i : Fin 3) : Plane :=
  if i = 0 then (1,0) else if i = 1 then (0,1) else (-1,-1)

def OnFan (v : Plane) : Prop := ∃ i : Fin 3, ∃ t : ℚ, 0 ≤ t ∧ v = t • ray i

lemma fan_min (x y : ℚ)
    (h₀ : ¬(0 < x ∧ 0 < y))
    (h₁ : ¬(x < 0 ∧ x < y)) (h₂ : ¬(y < 0 ∧ y < x)) :
    OnFan (x,y) := by
  rcases lt_trichotomy x y with h|h|h
  · have hx : x = 0 := by grind
    exact ⟨1, y, by linarith, by simp [ray, hx]⟩
  · exact ⟨2, -x, by grind, by simp [ray, h]⟩
  · have hy : y = 0 := by grind
    exact ⟨0, x, by linarith, by simp [ray, hy]⟩

variable {ι : Type*} [Fintype ι]

private def mass (r : ι → Fin 3) (t : ι → ℚ) (j : Fin 3) :=
  ∑ i, if r i = j then t i else 0

private lemma sum_of_rays (r : ι → Fin 3) (t : ι → ℚ)
    (hz : ∑ i, t i • ray (r i) = (0 : Plane)) :
    ∀ j, mass r t j = mass r t 2 := by
  have eq : ∀ i, t i • ray (r i) =
      ((if r i = 0 then t i else 0) - (if r i = 2 then t i else 0),
       (if r i = 1 then t i else 0) - (if r i = 2 then t i else 0)) := by
    intro i
    generalize r i = j
    fin_cases j <;> simp [ray]
  simp_rw [eq] at hz
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  rw [Prod.fst_sum] at hx
  rw [Prod.snd_sum] at hy
  simp only [sum_sub_distrib, Prod.fst_zero, Prod.snd_zero, sub_eq_zero] at hx hy
  intro j
  fin_cases j
  · exact hx
  · exact hy
  · rfl

def rayUnit (r : ι → Fin 3) (i : ι) : Plane :=
  ((↑(univ.filter (fun j => r j = r i)).card : ℚ)⁻¹) • ray (r i)

private lemma ray_normalize (r : ι → Fin 3) (t : ι → ℚ)
    (hz : ∑ i, t i • ray (r i) = (0 : Plane))
    (he : ∀ i j, r i = r j → t i • ray (r i) = t j • ray (r j)) (i : ι) :
    t i • ray (r i) = mass r t 2 • rayUnit r i := by
  let A := univ.filter (fun j => r j = r i)
  have ha : (A.card : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i,rfl⟩⟩ : 0 < A.card)
  have hsum : mass r t 2 • ray (r i) = (A.card : ℚ) • t i • ray (r i) := by
    rw [← sum_of_rays r t hz (r i)]
    unfold mass
    rw [← sum_filter, sum_smul]
    calc
      _ = ∑ _j ∈ A, t i • ray (r i) := by
        apply sum_congr rfl
        intro j hj
        have hj' : r j = r i := (mem_filter.mp hj).2
        have hij := he j i hj'
        rw [hj'] at hij
        exact hij
      _ = _ := by rw [sum_const, Nat.cast_smul_eq_nsmul]
  change _ = mass r t 2 • ((A.card : ℚ)⁻¹ • _)
  rw [smul_comm, hsum, inv_smul_smul₀ ha]

def signed (s : Bool) (v : Plane) := if s then v else -v

def signedScalar (s : Bool) (v : ℚ) := if s then v else -v

private lemma signed_smul (s : Bool) (t : ℚ) (v : Plane) :
    signed s (t • v) = t • signed s v := by cases s <;> simp [signed]

private lemma fan_neg {v : Plane} (h : OnFan v) (h' : OnFan (-v)) : v = 0 := by
  obtain ⟨i,t,ht,rfl⟩ := h
  obtain ⟨j,u,hu,he⟩ := h'
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  fin_cases i <;> fin_cases j <;>
    norm_num [ray, Prod.ext_iff] at hx hy ⊢ <;> grind

/-- On all but finitely many translates, there is no nonzero balanced collection
of shifted slopes in the three-ray fan. The common shift may depend on n. -/
theorem fan_balance (b : ι → Plane) (s : ι → Bool)
    (hpos : ∃ i, s i = true) (hneg : ∃ i, s i = false) :
    ∀ᶠ n : ℕ in cofinite, ∀ θ : Plane,
      (∀ i, OnFan (rotate n (b i + signed (s i) θ))) →
      (∑ i, rotate n (b i + signed (s i) θ) = (0 : Plane)) →
      ∀ i, b i + signed (s i) θ = 0 := by
  classical
  let d (i j : ι) := signed (s i) (b i) - signed (s j) (b j)
  have av (f : ι → ι → Plane) :
      ∀ᶠ n : ℕ in cofinite, ∀ i j, ∀ c : ℚ,
        rotate n (d i j) = c • f i j → rotate n (d i j) = 0 := by
    simp only [eventually_all]
    intro i j
    exact avoid_line _ _
  have a₁ : ∀ᶠ n : ℕ in cofinite, ∀ r : ι → Fin 3, ∀ i j, ∀ c : ℚ,
        rotate n (d i j) = c • ray (r i) → rotate n (d i j) = 0 := by
    rw [eventually_all]
    intro r
    exact av (fun i _ => ray (r i))
  have a₂ : ∀ᶠ n : ℕ in cofinite, ∀ r : ι → Fin 3, ∀ i j, ∀ c : ℚ,
        rotate n (d i j) = c • (signed (s i) (rayUnit r i) - signed (s j) (rayUnit r j)) →
        rotate n (d i j) = 0 := by
    rw [eventually_all]
    intro r
    exact av _
  filter_upwards [a₁, a₂] with n hn hn' θ hf hz
  let v := fun i => rotate n (b i + signed (s i) θ)
  have hd (i j : ι) : rotate n (d i j) = signed (s i) (v i) - signed (s j) (v j) := by
    unfold d v signed
    cases s i <;> cases s j <;> simp <;> abel
  have hfan := hf
  unfold OnFan at hf
  choose r t ht he using hf
  change ∀ i, v i = t i • ray (r i) at he
  change ∑ i, v i = (0 : Plane) at hz
  simp_rw [he] at hz
  have heq (i j : ι) (hr : r i = r j) : t i • ray (r i) = t j • ray (r j) := by
    have h : rotate n (d i j) = 0 := by
      apply hn r i j (signedScalar (s i) (t i) - signedScalar (s j) (t j))
      rw [hd, he, he, ← hr, sub_smul]
      cases s i <;> cases s j <;> simp [signed, signedScalar]
    rw [hd, he, he, ← hr, sub_eq_zero] at h
    rw [← hr]
    cases hi : s i <;> cases hj : s j <;> simp [signed,hi,hj] at h <;> try exact h
    all_goals
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      have ti := ht i
      have tj := ht j
      generalize r i = a at hx hy ⊢
      fin_cases a <;> norm_num [Prod.ext_iff,ray] at hx hy ⊢ <;> grind
  have hnorm (i : ι) : v i = mass r t 2 • rayUnit r i :=
    (he i).trans (ray_normalize r t hz heq i)
  have hequal (i j : ι) : signed (s i) (v i) = signed (s j) (v j) := by
    rw [← sub_eq_zero, ← hd]
    apply hn' r i j (mass r t 2)
    rw [hd, hnorm, hnorm, signed_smul, signed_smul, smul_sub]
  obtain ⟨p, hp⟩ := hpos
  obtain ⟨m, hm⟩ := hneg
  have hpm := hequal m p
  simp [signed, hm, hp] at hpm
  have hv : v p = 0 := fan_neg (hfan p) (by
    have he' : - v p = v m := by rw [← hpm, neg_neg]
    rw [he']
    exact hfan m)
  intro i
  apply rotate_injective n
  rw [map_zero]
  change v i = 0
  have h := hequal i p
  rw [hv] at h
  cases hs : s i <;> simp [signed, hp, hs] at h <;> exact h

end K55
