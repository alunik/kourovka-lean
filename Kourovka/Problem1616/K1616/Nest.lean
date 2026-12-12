import K1616.Cut
import K1616.Detect
import K1616.Expand

noncomputable section
namespace K1616
open Cut

private lemma larger_word (n m : ℕ) (h : n+1 < m) (c : Bool) :
    ∃ u v : Word, foldW m c = u * (FreeMonoid.of false * foldW n true) * v := by
  induction m generalizing c with
  | zero => omega
  | succ m ih =>
    by_cases he : n+1 = m
    · subst m
      exact ⟨foldW n false, FreeMonoid.of c * foldW (n+1) true,
        by simp only [foldW, mul_assoc]⟩
    obtain ⟨u,v,hv⟩ := ih (by omega) false
    exact ⟨u,v * FreeMonoid.of c * foldW m true,
      by rw [foldW, hv]; simp only [mul_assoc]⟩

private lemma lit_one : lit 0 1 := by
  constructor
  · intro w hw
    have he : w = 1 := by
      by_contra hn
      exact hw (by simp [MonoidAlgebra.one_def, Ne.symm hn])
    subst w
    rfl
  · intro c
    simp [foldW, MonoidAlgebra.one_def]

/-- Put the size d identity at stage d+1, reserving stage zero for the unit. -/
theorem witnesses_exist : ∃ P, Witnesses P := by
  classical
  choose k H hpos hhom hpi hword using detect
  let level : ℕ → ℕ := Nat.rec 0 (fun e a => a + k e)
  let P : ℕ → Poly := Nat.rec 1 (fun e a => expand a (H e))
  have level_step (e : ℕ) : level (e+1) = level e + k e := rfl
  have P_step (e : ℕ) : P (e+1) = expand (P e) (H e) := rfl
  have hlevel : StrictMono level := by
    apply strictMono_nat_of_lt_succ
    intro e
    rw [level_step]
    exact Nat.lt_add_of_pos_right (hpos e)
  have hlit (e : ℕ) : lit (level e) (P e) := by
    induction e with
    | zero => exact lit_one
    | succ e ih =>
      rw [level_step, P_step]
      exact lit_expand ih ⟨hhom e, hword e⟩
  have hblocks (d e : ℕ) (he : d ≤ e) : Blocks (P d) (P e) := by
    induction e, he using Nat.le_induction with
    | base => exact .base
    | succ e _ ih => rw [P_step]; exact ih.nested _
  refine ⟨P, rfl, (fun e => ⟨_, (hlit e).1⟩), ?_, ?_⟩
  · intro n
    obtain ⟨u,v,he⟩ := larger_word n (level (n+2)) (by
      have hnn : n+2 ≤ level (n+2) := hlevel.id_le (n+2)
      omega) false
    exact ⟨n+2,u,v,by rw [← he]; exact (hlit (n+2)).2 false⟩
  · intro f hf
    obtain ⟨d,M,i,hm⟩ := recognize f hf
    let L := 2 ^ level (d+1) - 1
    let j := 2*L+1
    have hlen : ∀ t : Word, (f^j).coeff t ≠ 0 → 2*L+1 ≤ t.length := short_pow f hf j
    refine ⟨j, ?_⟩
    intro e u v
    by_cases he : d+1 ≤ e
    · have hp : PI d (P (d+1)) := pi_expand (hpi d)
      have hv := vanish_PI hp M i hm j
      have hh : Homog L (P (d+1)) := (hlit (d+1)).1
      have hz := (hblocks (d+1) e he).vanishes hh hv hlen u v 1
        (by rw [FreeMonoid.length_one]; omega)
      simpa only [show mon 1 = 1 from rfl, one_mul] using hz
    · apply short_pair
      intro w hw
      have h₁ : w.length = 2^level e - 1 := (hlit e).1 w hw
      have h₂ : w.length ≤ L := by
        rw [h₁]
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 2 > 0)
          (hlevel.monotone (by omega : e ≤ d+1))) 1
      by_contra hn
      obtain ⟨t,rfl,ht⟩ := context hn
      have := hlen _ ht
      simp only [FreeMonoid.length_mul] at h₂
      omega

end K1616

