import K20111.LiftingLimit
import K20111.Symbols

/-! Finite products of correction maps with a fixed number of slots. -/
noncomputable section
namespace K20111.Lifting

structure Family (ι : Type) (N : Subgroup G) (m D : ℕ) (P : ℕ → V → Prop) where
  eval : (ι → G) → G
  init : eval 1 = 1
  mem : ∀ q, Good m q → eval q ∈ N
  congr : ∀ q' q n, 2 ≤ n → Good m q' → Good m q → Close n q' q →
    Deep n ((eval q').val - (eval q).val)
  correct : ∀ r v, P r v → ∀ q, Good m q →
    ∃ q', Good m q' ∧ Close (m+r) q' q ∧ symbol (D+r) (eval q' * (eval q)⁻¹) v

variable {ι : Type} {N : Subgroup G} {m D : ℕ} {P Q T : ℕ → V → Prop}

private def slot (i : Bool) (q : Bool × ι → G) : ι → G := fun a => q (i,a)

private def pack (x y : ι → G) : Bool × ι → G := fun a =>
  if a.1 then y a.2 else x a.2

private theorem right_quotient (a' a b' b : G) :
    a'*b'*(a*b)⁻¹ = (a'*a⁻¹)*(a*(b'*b⁻¹)*a⁻¹) := by group

/-- Join two independently adjustable products, retaining their original slots. -/
def Family.join (A : Family ι N m D P) (B : Family ι N m D Q) (hd : 2 ≤ D)
    (split : ∀ r v, T r v → ∃ x y, P r x ∧ Q r y ∧ v = x+y) :
    Family (Bool × ι) N m D T where
  eval q := A.eval (slot false q) * B.eval (slot true q)
  init := by
    change A.eval 1 * B.eval 1 = 1
    rw [A.init, B.init, one_mul]
  mem q h := N.mul_mem (A.mem _ (fun a => h (false,a))) (B.mem _ (fun a => h (true,a)))
  congr q' q n hn hg' hg hc := by
    have hx := A.congr (slot false q') (slot false q) n hn (fun a => hg' (false,a))
      (fun a => hg (false,a)) (fun a => hc (false,a))
    have hy := B.congr (slot true q') (slot true q) n hn (fun a => hg' (true,a))
      (fun a => hg (true,a)) (fun a => hc (true,a))
    exact level_div_iff.mp ((level_div_iff.mpr hx).diff_mul (level_div_iff.mpr hy) hn)
  correct r v hv q hg := by
    obtain ⟨x, y, hx, hy, rfl⟩ := split r v hv
    obtain ⟨a, ha, ca, sa⟩ := A.correct r x hx (slot false q) (fun k => hg (false,k))
    obtain ⟨b, hb, cb, sb⟩ := B.correct r y hy (slot true q) (fun k => hg (true,k))
    refine ⟨pack a b, ?_, ?_, ?_⟩
    · rintro ⟨i,k⟩
      cases i
      · exact ha k
      · exact hb k
    · rintro ⟨i,k⟩
      cases i
      · exact ca k
      · exact cb k
    · rw [right_quotient]
      have hr : 2 ≤ D+r := by omega
      exact sa.mul (sb.conj (A.eval (slot false q)) hr) hr

/-- Interpolate the complete target inside N. Only the parameter tuples are
passed through the limiting operation. -/
theorem Family.tail [Fintype ι] (A : Family ι N m D (fun r => Deep (D+r)))
    (hm : 2 ≤ m) (g : G) (hg : level D g) : g ∈ N := by
  have step (r : ℕ) (q : ι → G) (hq : Good m q)
      (he : Deep (D+r) (g.val - (A.eval q).val)) :
      ∃ q', Good m q' ∧ Close (m+r) q' q ∧ Deep (D+r+1) (g.val - (A.eval q').val) := by
    obtain ⟨q', hq', hc, hs⟩ :=
      A.correct r (disp (g * (A.eval q)⁻¹)) (level_div_iff.mpr he) q hq
    refine ⟨q', hq', hc, ?_⟩
    have h := hs.2.symm
    simp only [disp, sub_sub_sub_cancel_right] at h
    have ht := deep_right _ _ (A.eval q) _ h
    simpa only [inv_mul_cancel_right] using ht
  obtain ⟨q, hq, h⟩ := interpolate hm g hg A.eval A.init A.congr step
  rw [h]
  exact A.mem q hq

end K20111.Lifting
