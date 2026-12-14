import K1341.ComputableCode
import K1341.Bridge
import K1341.Transfer
import K1341.Canonical

namespace K1341
open Nat.Partrec (Code)

theorem numeral_value {G : Type} [Group G] (v : ℕ → G) (ho : D v (v 0))
    (hs : Closed v) (n : ℕ) :
    (num (zeroD v ho) (succD v hs) n).val = value (v 0) n := by
  induction n with
  | zero => simp [zeroD, value]
  | succ n ih =>
    rw [num_succ]
    change (num (zeroD v ho) (succD v hs) n).val ^ 8 = _
    rw [ih]
    simp only [value, pow_succ (8:ℕ), pow_mul]

theorem positive (n : ℕ) (h : ((Code.ofNatCode n).eval 0).Dom) : Common (sentence n) := by
  intro G _ _ v
  apply (sat_sentence v n).mpr
  intro ho hs hr
  obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp h
  have he := hr.eval hx
  rw [encode_ofNatCode, num_zero] at he
  let y := num (zeroD v ho) (succD v hs) x
  refine ⟨y.val, y.property, ?_⟩
  rw [← numeral_value v ho hs n]
  exact he

theorem reduction (n : ℕ) : Common (sentence n) ↔ ((Code.ofNatCode n).eval 0).Dom := by
  refine ⟨fun h => canonical n ?_, positive n⟩
  intro H v
  exact (sat_sentence v n).mp (h H (ultraTreeFree H) v)

/-- Kourovka 13.41 and Group World GA4. -/
theorem kourovka1341 : ¬ DecidableTheory := by
  rintro ⟨d, hd, hh⟩
  apply halting_not_computable
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp hd
  refine ComputablePred.computable_iff.mpr ⟨_, hf.comp code_primrec.to_comp, funext fun n => ?_⟩
  exact (propext ((hh _).trans (reduction n))).symm.trans (congrFun he (sentence n).code)

end K1341
