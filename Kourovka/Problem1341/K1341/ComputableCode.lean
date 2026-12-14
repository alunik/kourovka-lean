import K1341.Bridge

namespace K1341

private def PT (f : ℕ → Tm) := Primrec (fun n => (f n).code)
private def PF (f : ℕ → Fm) := Primrec (fun n => (f n).code)
private theorem t (a : Tm) : PT (fun _ => a) := Primrec.const _
private theorem p (a : Fm) : PF (fun _ => a) := Primrec.const _

private theorem mt {a b : ℕ → Tm} (ha : PT a) (hb : PT b) :
    PT (fun n => .mul (a n) (b n)) := by
  simp only [PT, Tm.code] at *
  exact Primrec₂.natPair.comp (Primrec.const _) (Primrec₂.natPair.comp ha hb)
private theorem it {a : ℕ → Tm} (ha : PT a) :
    PT (fun n => .inv (a n)) := by
  simp only [PT, Tm.code] at *
  exact Primrec₂.natPair.comp (Primrec.const _) ha
private theorem nt (a : Tm) :
    PT (fun n => .pow a (8^n)) := by
  have hw : Primrec (fun n : ℕ => (8:ℕ)^n) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 8) Primrec.id
  simp only [PT, Tm.code]
  exact Primrec₂.natPair.comp (Primrec.const _) (Primrec₂.natPair.comp (Primrec.const _) hw)
private theorem eqf {a b : ℕ → Tm} (ha : PT a) (hb : PT b) :
    PF (fun n => .eq (a n) (b n)) := by
  simp only [PT, PF, Fm.code] at *
  exact Primrec₂.natPair.comp (Primrec.const _) (Primrec₂.natPair.comp ha hb)
private theorem cj {a b : ℕ → Fm} (ha : PF a) (hb : PF b) :
    PF (fun n => .conj (a n) (b n)) := by
  simp only [PF, Fm.code] at *
  exact Primrec₂.natPair.comp (Primrec.const _) (Primrec₂.natPair.comp ha hb)
private theorem im {a b : ℕ → Fm} (ha : PF a) (hb : PF b) :
    PF (fun n => .imp (a n) (b n)) := by
  simp only [PF, Fm.code] at *
  exact Primrec₂.natPair.comp (Primrec.const _) (Primrec₂.natPair.comp ha hb)
private theorem ng {a : ℕ → Fm} (ha : PF a) :
    PF (fun n => .neg (a n)) := by
  simp only [PF, Fm.code] at *
  exact Primrec₂.natPair.comp (Primrec.const _) ha
private theorem exf {a : ℕ → Fm} (ha : PF a) :
    PF (fun n => .ex (a n)) := by
  simp only [PF, Fm.code] at *
  exact Primrec₂.natPair.comp (Primrec.const _) ha

private def w (n : ℕ) : Tm :=
  let q := Tm.mul (.mul (.pow (.var 1) (8^n)) (.pow (.var 1) 2)) (.pow (.var 0) 4)
  .mul (.mul (.mul (.var 2) q) (.var 7)) (.inv q)

private theorem hw1 : PT (fun n => (w n).shift) := by
  let h := mt (mt (nt (.var 2)) (t (.pow (.var 2) 2))) (t (.pow (.var 1) 4))
  exact mt (mt (mt (t (.var 3)) h) (t (.var 8))) (it h)

private theorem hw2 : PT (fun n => (w n).shift.shift) := by
  let h := mt (mt (nt (.var 3)) (t (.pow (.var 3) 2))) (t (.pow (.var 2) 4))
  exact mt (mt (mt (t (.var 4)) h) (t (.var 9))) (it h)

private theorem pm : PF (fun n => markF (w n)) := by
  exact exf (cj (eqf (mt (t (.var 0)) hw1) (mt hw1 (t (.var 0))))
    (cj (p (nonsq (.var 0))) (ng (exf (eqf (t (.pow (.var 0) 2)) (mt hw2 (t (.var 1))))))))

theorem code_primrec : Primrec (fun n => (sentence n).code) :=
  im (p antecedent) (exf (cj (p (domF 1 (.var 0))) pm))

end K1341
