import K20111.Symbols
import K20111.Taylor

/-! A product of three commutators and its first variations. -/
noncomputable section
open MvPowerSeries
namespace K20111
namespace Slots
variable {m n d r s : ℕ} {N : Subgroup G} {g a b c e : G} {v w : V}

theorem cmt_mem (hn : NormalIn N m) (hg : g ∈ N) (ha : level m a) :
    Cmt g a ∈ N := by
  simpa only [Cmt, mul_inv_rev, ← mul_assoc] using
    N.mul_mem (hn _ ha _ hg) (N.inv_mem hg)

theorem cmt_congr (hn : 2 ≤ n) (g : G) (h : level n (a*b⁻¹)) :
    level n (Cmt g a * (Cmt g b)⁻¹) :=
  (h.diff_mul (level.refl g n) hn).diff_mul
    (((level.refl g n).diff_mul h hn).diff_inv hn) hn

theorem prod_step (ha : symbol n (a*b⁻¹) v) (hc : symbol n (c*e⁻¹) w) (hn : 2 ≤ n) :
    symbol n (a*c*(b*e)⁻¹) (v+w) := by
  rw [show a*c*(b*e)⁻¹ = a*b⁻¹ * (b*(c*e⁻¹)*b⁻¹) by group]
  exact ha.mul (hc.conj b hn) hn

theorem cmt_step {p t : ℕ} (hg : symbol p g v) (hb : symbol t b w)
    (hp : 2 ≤ p) (ht : 2 ≤ t) (a : G) :
    symbol (p+t-1) (Cmt g (a*b) * (Cmt g a)⁻¹) (bracket v w) := by
  rw [show Cmt g (a*b) * (Cmt g a)⁻¹ = a * Cmt g b * a⁻¹ by unfold Cmt; group]
  exact (hg.cmt hb hp ht).conj _ (by omega)

def prod3 (a b c : G) (q : Fin 3 → G) : G :=
  Cmt a (q 0) * Cmt b (q 1) * Cmt c (q 2)

theorem prod3_one (a b c : G) : prod3 a b c 1 = 1 := by simp [prod3, Cmt]

theorem prod3_mem (hn : NormalIn N m) (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N)
    (q : Fin 3 → G) (hq : ∀ i, level m (q i)) : prod3 a b c q ∈ N :=
  N.mul_mem (N.mul_mem (cmt_mem hn ha (hq 0)) (cmt_mem hn hb (hq 1))) (cmt_mem hn hc (hq 2))

theorem prod3_congr (a b c : G) (q' q : Fin 3 → G) (hn : 2 ≤ n)
    (h : ∀ i, level n (q' i * (q i)⁻¹)) :
    level n (prod3 a b c q' * (prod3 a b c q)⁻¹) :=
  ((cmt_congr hn a (h 0)).diff_mul (cmt_congr hn b (h 1)) hn).diff_mul
    (cmt_congr hn c (h 2)) hn

theorem update {a b c : G} {A B C : V} {i j : Bool} {H : R}
    (ha : symbol (d+r-1) a A) (hb : symbol (d+(r+1)-1) b B)
    (hc : symbol (d+(r+2)-1) c C)
    (hd : 2 ≤ d) (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : 2 ≤ m) (hms : m ≤ s)
    (hH : O s H) (q : Fin 3 → G) (hq : ∀ k, level m (q k)) :
    ∃ q' : Fin 3 → G, (∀ k, level m (q' k)) ∧ (∀ k, level s (q' k * (q k)⁻¹)) ∧
    symbol (d+r+s) (prod3 a b c q' * (prod3 a b c q)⁻¹)
      (bracket A (vec j (H * X i ^ 2)) + bracket B (vec j (H * X i)) + bracket C (vec j H)) := by
  have h0 := symbol.make (deep_vec j (hH.mul ((O.X i).pow 2))) (by omega)
  have h1 := symbol.make (deep_vec j (hH.mul (O.X i))) (by omega)
  have h2 := symbol.make (deep_vec j hH) hs
  let t0 := make (vec j (H * X i ^ 2)) ((deep_vec j (hH.mul ((O.X i).pow 2))).mono (by omega))
  let t1 := make (vec j (H * X i)) ((deep_vec j (hH.mul (O.X i))).mono (by omega))
  let t2 := make (vec j H) ((deep_vec j hH).mono hs)
  let t : Fin 3 → G := fun k => if k = 0 then t0 else if k = 1 then t1 else t2
  have tlev (k : Fin 3) : level s (t k) := by
    unfold t
    split
    · exact h0.level.mono (by omega)
    split
    · exact h1.level.mono (by omega)
    · exact h2.level
  refine ⟨fun k => q k * t k, fun k => (hq k).mul ((tlev k).mono hms) hm,
    fun k => (tlev k).conj _ hs, ?_⟩
  have ha' := cmt_step ha h0 (by omega) (by omega) (q 0)
  have hb' := cmt_step hb h1 (by omega) (by omega) (q 1)
  have hc' := cmt_step hc h2 (by omega) hs (q 2)
  rw [show d+r-1+(s+1*2)-1 = d+r+s by omega] at ha'
  rw [show d+(r+1)-1+(s+1)-1 = d+r+s by omega] at hb'
  rw [show d+(r+2)-1+s-1 = d+r+s by omega] at hc'
  exact prod_step (prod_step ha' hb' (by omega)) hc' (by omega)
end Slots
end K20111
