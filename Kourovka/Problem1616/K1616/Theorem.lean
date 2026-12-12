import K1616.Nest
import K1616.Quotient
import K1616.Assemble
import K1616.Classes

namespace K1616

/-- One bi-ordered group has two left Engel elements with non-Engel product. -/
theorem counterexample : Answer := by
  obtain ⟨P,hP⟩ := witnesses_exist
  obtain ⟨S,ring,alg,σ,faith,nil,x,y,hx,hy,hw⟩ := quotient_example hP
  exact assemble S σ faith nil x y hx hy hw

/-- Negative answers to all four parts of V. V. Bludov's Problem 16.16. -/
theorem kourovka_16_16 : FourNegatives := classes counterexample

end K1616
