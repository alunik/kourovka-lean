import K1341.Structure
import K1341.Formulas

/-! Literal first-order formulas for the sixteen clauses of Rules.
The theorem sat_axioms checks the de Bruijn binding and translation
of every quantified variable against the semantic clauses. -/
namespace K1341

def clause1 : Fm :=
  (boundF 0 (relF 1 0 (.var 0) (.var 1) (.var 0)))

def clause2 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (.imp (relF 3 0 (.var 2) (.var 1) (.var 0))
      (relF 3 0 (.var 2) (.pow (.var 1) 8) (.pow (.var 0) 8))))))

def clause3 : Fm :=
  (boundF 0 (relF 1 1 (.var 0) (.var 1) (.var 1)))

def clause4 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (boundF 3
    (.imp (relF 4 1 (.var 3) (.var 2) (.var 1))
      (.imp (relF 4 0 (.var 1) (.var 3) (.var 0))
      (relF 4 1 (.var 3) (.pow (.var 2) 8) (.var 0))))))))

def clause5 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (boundF 3
    (boundF 4 (.imp (relF 5 0 (.pow (.var 4) 8) (.var 2) (.var 3))
      (.imp (relF 5 1 (.var 3) (.var 3) (.var 1))
      (.imp (relF 5 0 (.var 1) (.var 4) (.var 0))
      (relF 5 2 (.var 4) (.var 3) (.var 0))))))))))

def clause6 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (boundF 3
    (boundF 4 (boundF 5 (.imp (relF 6 0 (.var 4) (.var 3) (.var 5))
      (.imp (relF 6 1 (.var 5) (.var 5) (.var 2))
      (.imp (relF 6 0 (.var 2) (.var 5) (.var 1))
      (.imp (relF 6 0 (.var 1) (.var 4) (.var 0))
      (relF 6 2 (.var 5) (.var 4) (.var 0))))))))))))

def clause7 : Fm :=
  (boundF 0 (relF 1 3 (.var 1) (.var 0) (.var 1)))

def clause8 : Fm :=
  (boundF 0 (relF 1 3 (.pow (.var 1) 8) (.var 0) (.pow (.var 0) 8)))

def clause9 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (.imp (relF 3 2 (.var 2) (.var 1) (.var 0))
      (relF 3 3 (.pow (.pow (.var 3) 8) 8) (.var 0) (.var 2))))))

def clause10 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (.imp (relF 3 2 (.var 2) (.var 1) (.var 0))
      (relF 3 3 (.pow (.pow (.pow (.var 3) 8) 8) 8) (.var 0) (.var 1))))))

def clause11 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (boundF 3
    (boundF 4 (boundF 5 (boundF 6 (boundF 7
    (.imp (relF 8 2 (.var 7) (.var 6) (.var 5))
      (.imp (relF 8 1 (.pow (.pow (.pow (.pow (.var 8) 8) 8) 8) 8) (.pow (.var 5) 8) (.var 4))
      (.imp (relF 8 3 (.var 7) (.var 3) (.var 2))
      (.imp (relF 8 3 (.var 6) (.var 3) (.var 1))
      (.imp (relF 8 2 (.var 2) (.var 1) (.var 0))
      (relF 8 3 (.var 4) (.var 3) (.var 0)))))))))))))))

def clause12 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (boundF 3
    (boundF 4 (boundF 5 (boundF 6 (.imp (relF 7 2 (.var 6) (.var 5) (.var 4))
      (.imp (relF 7 1 (.pow (.pow (.pow (.pow (.var 7) 8) 8) 8) 8) (.pow (.var 4) 8) (.var 3))
      (.imp (relF 7 3 (.var 5) (.var 2) (.var 1))
      (.imp (relF 7 3 (.var 6) (.var 1) (.var 0))
      (relF 7 3 (.pow (.pow (.var 3) 8) 8) (.var 2) (.var 0)))))))))))))

def clause13 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (boundF 3
    (boundF 4 (boundF 5 (boundF 6 (.imp (relF 7 2 (.var 6) (.var 5) (.var 4))
      (.imp (relF 7 1 (.pow (.pow (.pow (.pow (.var 7) 8) 8) 8) 8) (.pow (.var 4) 8) (.var 3))
      (.imp (relF 7 2 (.var 2) (.var 7) (.var 1))
      (.imp (relF 7 3 (.var 6) (.var 2) (.var 0))
      (relF 7 3 (.pow (.var 3) 8) (.var 1) (.var 0)))))))))))))

def clause14 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (boundF 3
    (boundF 4 (boundF 5 (boundF 6 (boundF 7
    (boundF 8 (boundF 9 (boundF 10 (boundF 11
    (.imp (relF 12 2 (.var 11) (.var 10) (.var 9))
      (.imp (relF 12 1 (.pow (.pow (.pow (.pow (.var 12) 8) 8) 8) 8) (.pow (.var 9) 8) (.var 8))
      (.imp (relF 12 2 (.var 7) (.var 6) (.var 5))
      (.imp (relF 12 3 (.pow (.var 8) 8) (.var 5) (.var 4))
      (.imp (relF 12 2 (.var 6) (.var 4) (.var 3))
      (.imp (relF 12 2 (.var 7) (.var 3) (.var 2))
      (.imp (relF 12 3 (.var 10) (.var 2) (.var 1))
      (.imp (relF 12 2 (.var 7) (.pow (.var 6) 8) (.var 0))
      (relF 12 3 (.pow (.var 8) 8) (.var 0) (.var 1))))))))))))))))))))))

def clause15 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (boundF 3
    (boundF 4 (.imp (relF 5 1 (.pow (.pow (.pow (.pow (.var 5) 8) 8) 8) 8) (.pow (.var 4) 8) (.var 3))
      (.imp (relF 5 2 (.var 2) (.var 1) (.var 0))
      (.imp (relF 5 3 (.var 4) (.var 0) (.var 5))
      (relF 5 3 (.pow (.pow (.pow (.var 3) 8) 8) 8) (.var 0) (.var 1))))))))))

def clause16 : Fm :=
  (boundF 0 (boundF 1 (boundF 2 (boundF 3
    (boundF 4 (boundF 5 (boundF 6 (boundF 7
    (.imp (relF 8 1 (.pow (.pow (.pow (.pow (.var 8) 8) 8) 8) 8) (.pow (.var 7) 8) (.var 6))
      (.imp (relF 8 2 (.var 5) (.var 4) (.var 3))
      (.imp (relF 8 3 (.var 7) (.var 3) (.pow (.var 2) 8))
      (.imp (relF 8 2 (.var 5) (.pow (.var 4) 8) (.var 1))
      (.imp (relF 8 3 (.pow (.pow (.pow (.var 6) 8) 8) 8) (.var 1) (.var 0))
      (relF 8 3 (.pow (.pow (.pow (.var 6) 8) 8) 8) (.var 3) (.var 0)))))))))))))))

def axiomsF : Fm :=
  (.conj clause1
    (.conj clause2
    (.conj clause3
    (.conj clause4
    (.conj clause5
    (.conj clause6
    (.conj clause7
    (.conj clause8
    (.conj clause9
    (.conj clause10
    (.conj clause11
    (.conj clause12
    (.conj clause13
    (.conj clause14
    (.conj clause15
    clause16)))))))))))))))

def antecedent : Fm :=
  .conj (domF 0 (.var 0)) (.conj (boundF 0 (domF 1 (.pow (.var 0) 8))) axiomsF)

def sentence (n : ℕ) : Fm :=
  .imp antecedent (.ex (.conj (domF 1 (.var 0))
    (relF 1 3 (.pow (.var 1) (8 ^ n)) (.var 1) (.var 0))))

variable {G : Type} [Group G] (v : ℕ → G)

set_option maxHeartbeats 2800000 in
theorem sat_axioms (ho : D v (v 0)) (hs : Closed v) :
    axiomsF.sat v ↔ Rules (zeroD v ho) (succD v hs)
      (table v 0) (table v 1) (table v 2) (table v 3) := by
  simp only [axiomsF, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16,
    Fm.sat, sat_bound, sat_rel, Tm.val, Rules, Subtype.forall]
  rfl

theorem sat_sentence (n : ℕ) : (sentence n).sat v ↔ ValidAt v n := by
  simp only [sentence, antecedent, Fm.sat, sat_dom, Tm.val, sat_bound, sat_rel]
  constructor
  · intro h ho hs hr
    exact h ⟨ho, hs, (sat_axioms v ho hs).mpr hr⟩
  · rintro h ⟨ho, hs, hr⟩
    exact h ho hs ((sat_axioms v ho hs).mp hr)

end K1341
