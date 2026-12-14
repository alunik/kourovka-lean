import K1234.Statement

noncomputable section
namespace Kazarin
open scoped Classical

variable {G Q D : Type} [Group G] [Group Q] [Group D]

lemma fibre [Fintype G] [Fintype D] (f : D →* G) (v : G) :
    ∑ a, (if f a = v then (1 : ℝ) else 0) =
      (Fintype.card D : ℝ) * if v ∈ f.range then (Nat.card f.range : ℝ)⁻¹ else 0 := by
  by_cases hv : v ∈ f.range
  · rw [ite_eq_left hv]
    obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hv
    let h (y : f.range) : ℝ := ∑ a, if f a = y.val then (1 : ℝ) else 0
    have he (y : f.range) : h y = h (f.rangeRestrict u) := by
      obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp y.property
      refine Fintype.sum_equiv (Equiv.mulLeft (u*b⁻¹)) _ _ ?_
      intro a
      change (if f a = y.val then (1 : ℝ) else 0) =
        if f (u*b⁻¹*a) = f u then 1 else 0
      have ha : f a = y.val ↔ f (u*b⁻¹*a) = f u := by
        rw [map_mul, map_mul, map_inv, hb, mul_assoc, mul_eq_left, inv_mul_eq_one]
        exact eq_comm
      simp only [ha]
    have ht : ∑ y, h y = (Fintype.card D : ℝ) := by
      unfold h
      rw [Finset.sum_comm]
      have ea (a : D) : ∑ y : f.range, (if f a = y.val then (1 : ℝ) else 0) = 1 := by
        have hx (y : f.range) : f a = y.val ↔ f.rangeRestrict a = y := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        simpa only [hx] using
          (Fintype.sum_ite_eq (f.rangeRestrict a) (fun _ => (1 : ℝ)))
      simp [ea]
    simp_rw [he] at ht
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
    rw [Nat.card_eq_fintype_card, ← ht, mul_comm (Fintype.card f.range : ℝ),
      mul_inv_cancel_right₀ (by positivity)]
    rfl
  · have ha (a : D) : f a ≠ v := fun e => hv ⟨a,e⟩
    simp [ha, hv]

def parts (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π) :
    Q × π.ker ≃ G where
  toFun p := s p.1 * (p.2 : G)
  invFun x := (π x, ⟨(s (π x))⁻¹ * x, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]⟩)
  left_inv := by
    rintro ⟨q,a⟩
    have ha := MonoidHom.mem_ker.mp a.property
    apply Prod.ext
    · simp [ha, hs q]
    · apply Subtype.ext
      simp [ha, hs q]
  right_inv := by intro x; simp

def splitTuples (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π) (n : ℕ) :
    (Fin n → Q × Q) × (Fin n → π.ker × π.ker) ≃ (Fin n → G × G) where
  toFun p := twist π.ker (liftTuple s p.1) p.2
  invFun t :=
    (fun i => (((parts π s hs).symm (t i).1).1, ((parts π s hs).symm (t i).2).1),
     fun i => (((parts π s hs).symm (t i).1).2, ((parts π s hs).symm (t i).2).2))
  left_inv := by
    rintro ⟨t,a⟩
    apply Prod.ext <;> funext i <;>
      have h (q : Q) (b : π.ker) : (parts π s hs).symm (s q * b) = (q,b) :=
        (parts π s hs).symm_apply_apply (q,b)
    · simp [twist, liftTuple, h]
    · simp [twist, liftTuple, h]
  right_inv := by
    intro t
    funext i
    exact Prod.ext ((parts π s hs).apply_symm_apply (t i).1)
      ((parts π s hs).apply_symm_apply (t i).2)

def moment (G : Type) [Group G] [Fintype G] (n : ℕ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ ^ (2*n) * ∑ t : Fin n → G × G, if word n t = 1 then 1 else 0

theorem lift_count [Fintype G] [Fintype Q] (π : G →* Q) (s : Q → G)
    (hs : Function.RightInverse s π) (n : ℕ)
    (herr : ∀ v : Fin n → G × G, ∃ f : (Fin n → π.ker × π.ker) →* G,
      f.range = band π.ker n v ∧
      ∀ a, f a = word n (twist π.ker v a) * (word n v)⁻¹) :
    moment G n = row π.ker s n := by
  have h (t : Fin n → Q × Q) :
      (∑ a : Fin n → π.ker × π.ker, if word n (twist π.ker (liftTuple s t) a) = 1
        then (1 : ℝ) else 0) =
      (Fintype.card π.ker : ℝ)^(2*n) * marked π.ker n (liftTuple s t) := by
    obtain ⟨f, hf, hval⟩ := herr (liftTuple s t)
    have ha (a : Fin n → π.ker × π.ker) :
        word n (twist π.ker (liftTuple s t) a) = 1 ↔ f a = (word n (liftTuple s t))⁻¹ := by
      rw [hval, mul_eq_right]
    simp_rw [ha]
    rw [fibre]
    simp [hf, marked, pow_mul, sq]
  have hcard : Fintype.card G = Fintype.card Q * Fintype.card π.ker := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (parts π s hs).symm
  unfold moment row
  rw [← Equiv.sum_comp (splitTuples π s hs n)
      (fun t => if word n t = 1 then (1 : ℝ) else 0), Fintype.sum_prod_type]
  change _ * (∑ t : Fin n → Q × Q, ∑ a : Fin n → π.ker × π.ker,
    if word n (twist π.ker (liftTuple s t) a) = 1 then (1 : ℝ) else 0) = _
  simp_rw [h]
  rw [← Finset.mul_sum, hcard, Nat.cast_mul, mul_inv, mul_pow, mul_assoc,
    ← mul_assoc ((Fintype.card π.ker : ℝ)⁻¹ ^ (2*n)), inv_pow (Fintype.card π.ker : ℝ), inv_mul_cancel₀ (by positivity),
    one_mul]

end Kazarin
