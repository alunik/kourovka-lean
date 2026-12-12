import Roman.Words
import Roman.Structure

/-! Capturing a conjugate of each commutator in the rational intersection. -/

open scoped Pointwise

namespace Roman

variable {G : Type*} [Group G]

/-- The five blocks of powers walk between the two chosen sites and back,
with an arbitrary initial and final displacement. -/
private theorem walk_comm (u a : G) (i j : ℤ) (m : ℕ) :
    (u^m)⁻¹ * ((u^i*a*(u^i)⁻¹) * (u^j*a*(u^j)⁻¹) *
      (u^i*a*(u^i)⁻¹)⁻¹ * (u^j*a*(u^j)⁻¹)⁻¹) * u^m ∈ walk u a := by
  let Z := Set.range (fun k : ℤ => u ^ k)
  have step (p q : ℤ) : (u^p)⁻¹ * u^q ∈ Z :=
    ⟨-p + q, by dsimp only; rw [zpow_add, zpow_neg]⟩
  have f₀ : (u^m)⁻¹ * u^i ∈ Z := by simpa only [zpow_natCast] using step m i
  have f₁ := step i j
  have f₂ := step j i
  have f₃ : (u^j)⁻¹ * u^m ∈ Z := by simpa only [zpow_natCast] using step j m
  have ha : a ∈ ({a} : Set G) := rfl
  have hb : a⁻¹ ∈ ({a⁻¹} : Set G) := rfl
  have w₁ := Set.mul_mem_mul (Set.mul_mem_mul f₀ ha) f₁
  have w₂ := Set.mul_mem_mul (Set.mul_mem_mul w₁ ha) f₂
  have w₃ := Set.mul_mem_mul (Set.mul_mem_mul w₂ hb) f₁
  have w₄ := Set.mul_mem_mul (Set.mul_mem_mul w₃ hb) f₃
  simpa only [walk, Z, mul_inv_rev, inv_inv, mul_assoc] using w₄

private theorem surround {u x a l : G} {m : ℕ} {L : Set G} (hl : l ∈ L)
    (hw : (u^m)⁻¹ * x * u^m ∈ walk u a) :
    l * (u^m)⁻¹ * x * (l * (u^m)⁻¹)⁻¹ ∈ L * walk u a * L⁻¹ := by
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using
    Set.mul_mem_mul (Set.mul_mem_mul hl hw) (Set.inv_mem_inv.mpr hl)

theorem capture [Group.IsSolvable G] (o : OrbitLaw G) (P : Subgroup G) [P.Normal]
    (hn : Noeth P) (u a b : G) (i j : ℤ)
    (hx : (u^i*a*(u^i)⁻¹) * (u^j*a*(u^j)⁻¹) *
      (u^i*a*(u^i)⁻¹)⁻¹ * (u^j*a*(u^j)⁻¹)⁻¹ ∈ P) :
    ∃ g : G, g * ((u^i*a*(u^i)⁻¹) * (u^j*a*(u^j)⁻¹) *
      (u^i*a*(u^i)⁻¹)⁻¹ * (u^j*a*(u^j)⁻¹)⁻¹) * g⁻¹ ∈ test u a b := by
  obtain ⟨n,hn',hc⟩ := action_step o P hn u b
  have pos (k : ℕ) (hk : 0 < k) : u^k ∈ Set.range (fun r : ℕ => u ^ (r+1)) :=
    ⟨k-1, by dsimp only; rw [Nat.sub_add_cancel hk]⟩
  have hb : b ∈ ({b} : Set G) := rfl
  have hbi : b⁻¹ ∈ ({b⁻¹} : Set G) := rfl
  have h₂ := pos (2*n) (by omega)
  have hl : b * u^n * b⁻¹ * u^(2*n) * b ∈ leftWord u b :=
    Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul
      (Set.mul_mem_mul hb (pos n hn')) hbi) h₂) hb
  have hj : u^(2*n) * b ∈ rightWord u b := Set.mul_mem_mul h₂ hb
  refine ⟨b * u^n * b⁻¹ * u^(2*n) * b * (u^(3*n))⁻¹,
    surround hl (walk_comm u a i j (3*n)), ?_⟩
  rw [hc _ hx]
  exact surround hj (walk_comm u a i j (2*n))

end Roman
