import K1616.Defs

namespace K1616

/-- The four negative answers to Problem 16.16, in order. In each
assertion the proposed subgroup must contain exactly the Engel elements. -/
def FourNegatives : Prop :=
  (¬ ∀ (G : Type) (_grp : Group G),
    (∀ x : G, x ^ 2 = 1 → x = 1) →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ LeftEngel x) ∧
  (¬ ∀ (G : Type) (_grp : Group G),
    (∀ (x : G) (n : ℕ), 0 < n → x ^ n = 1 → x = 1) →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ LeftEngel x) ∧
  (¬ ∀ (G : Type) (_grp : Group G) (_ord : LinearOrder G),
    (∀ a b c : G, a < b → a*c < b*c) →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ LeftEngel x) ∧
  (¬ ∀ (G : Type) (_grp : Group G) (_ord : LinearOrder G),
    (∀ a b c : G, a < b → c*a < c*b ∧ a*c < b*c) →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ LeftEngel x)

/-- One bi-ordered group with a product outside the Engel set refutes all
four subgroup assertions. Right translations alone rule out torsion. -/
theorem classes (h : Answer) : FourNegatives := by
  obtain ⟨G, grp, ord, bi, r, s, hr, hs, hrs⟩ := h
  have fails : ¬ ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ LeftEngel x := by
    rintro ⟨H, hH⟩
    exact hrs ((hH (r * s)).mp (H.mul_mem ((hH r).mpr hr) ((hH s).mpr hs)))
  have right (a b c : G) (hab : a < b) : a*c < b*c := (bi a b c hab).2
  have torsionFree (x : G) (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) : x = 1 := by
    rcases lt_trichotomy x 1 with hlt | he | hgt
    · have dec : StrictAnti (fun k : ℕ => x ^ k) := by
        apply strictAnti_nat_of_succ_lt
        intro k
        simpa only [pow_succ', one_mul] using right x 1 (x ^ k) hlt
      exact (hn.ne (dec.injective ((pow_zero x).trans hx.symm))).elim
    · exact he
    · have inc : StrictMono (fun k : ℕ => x ^ k) := by
        apply strictMono_nat_of_lt_succ
        intro k
        simpa only [pow_succ', one_mul] using right 1 x (x ^ k) hgt
      exact (hn.ne (inc.injective ((pow_zero x).trans hx.symm))).elim
  exact ⟨fun ha => fails (ha G grp (fun x => torsionFree x 2 (by decide))),
    fun hb => fails (hb G grp torsionFree),
    fun hc => fails (hc G grp ord right),
    fun hd => fails (hd G grp ord bi)⟩

end K1616
