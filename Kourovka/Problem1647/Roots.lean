import Basic

set_option autoImplicit false
noncomputable section

namespace Conrad
variable {A : Type} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

/-- Positive elements in the totally ordered part are separated by rational cuts. -/
private theorem cut_sep
    (arch : ∀ x y : A, (∀ n : ℕ, n • x ≤ y) → x ≤ 0)
    (u x y : A) (hu : 0 < u) (hx : 0 ≤ x) (hxy : x < y)
    (ht : ∀ n : ℕ, u ≤ n • (y - x) ∨ n • (y - x) ≤ u) :
    ∃ m n : ℕ, ¬m • u ≤ n • x ∧ m • u ≤ n • y := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬n • (y-x) ≤ u := by
    by_contra! h
    exact (sub_pos.mpr hxy).not_ge (arch _ _ h)
  have hu' := (ht n).resolve_right hn
  rw [nsmul_sub, le_sub_iff_add_le] at hu'
  have hev : ∃ m : ℕ, ¬m • u ≤ n • x := by
    by_contra! h
    exact hu.not_ge (arch _ _ h)
  have hmin := Nat.find_spec hev
  have hp : Nat.find hev ≠ 0 := by
    intro he
    apply hmin
    rw [he, zero_smul]
    exact nsmul_nonneg hx _
  refine ⟨Nat.find hev, n, hmin, ?_⟩
  have hh : (Nat.find hev - 1) • u ≤ n • x :=
    not_not.mp (Nat.find_min hev (Nat.sub_lt (Nat.pos_of_ne_zero hp) (by decide)))
  calc
    _ = u + (Nat.find hev - 1) • u := by
      rw [add_comm, ← succ_nsmul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)]
    _ ≤ u + n • x := add_le_add_right hh _
    _ ≤ _ := hu'

-- Keep the arbitrary proposed lattice order distinct from the ambient pointwise order.
attribute [-instance] Finsupp.instLE Finsupp.preorder Finsupp.partialorder
  Finsupp.semilatticeInf Finsupp.semilatticeSup Finsupp.lattice

variable {I : Type} {G : AddSubgroup (E I)}
variable [Lattice G] [IsOrderedAddMonoid G]

private theorem root_incomparable
    (arch : ∀ x y : G, (∀ n : ℕ, n • x ≤ y) → x ≤ 0)
    (big : ¬ ∃ f : I → Set (ℤ × ℕ), Function.Injective f)
    (mem : ∀ i : I, (Finsupp.single i (1 : ℚ), (0 : W I)) ∈ G)
    (closed : ∀ x : G, x.val.2 = 0 → (|x|).val.2 = 0) :
    ∃ x : G, x.val.2 = 0 ∧ ¬x ≤ 0 ∧ ¬0 ≤ x := by
  classical
  by_contra hs
  have comp (x : G) (hx : x.val.2 = 0) : x ≤ 0 ∨ 0 ≤ x :=
    or_iff_not_imp_left.mpr fun hl => by
      by_contra hr
      exact hs ⟨x,hx,hl,hr⟩
  have total (x y : G) (hx : x.val.2 = 0) (hy : y.val.2 = 0) : x ≤ y ∨ y ≤ x := by
    simpa only [sub_nonpos, sub_nonneg] using
      comp (x - y) (by change x.val.2 - y.val.2 = 0; rw [hx, hy, sub_zero])
  let e : I → G := fun i => ⟨_, mem i⟩
  let v : I → G := fun i => |e i|
  have root (i : I) : (v i).val.2 = 0 := closed (e i) rfl
  have nonneg (i : I) : 0 ≤ v i := abs_nonneg _
  have coord (i : I) : (v i).val.1 i ≠ 0 := by
    change (|e i|).val.1 i ≠ 0
    rcases comp (e i) rfl with h | h
    · rw [abs_of_nonpos h]
      change (-Finsupp.single i (1 : ℚ)) i ≠ 0
      simp
    · rw [abs_of_nonneg h]
      change Finsupp.single i (1 : ℚ) i ≠ 0
      simp
  have off (i j : I) (hij : i ≠ j) : (v j).val.1 i = 0 := by
    change (|e j|).val.1 i = 0
    rcases comp (e j) rfl with h | h
    · rw [abs_of_nonpos h]
      change (-Finsupp.single j (1 : ℚ)) i = 0
      simp [hij]
    · rw [abs_of_nonneg h]
      change Finsupp.single j (1 : ℚ) i = 0
      simp [hij]
  have ne : Nonempty I := by
    by_contra h
    exact big ⟨fun _ => ∅, fun {i} => (h ⟨i⟩).elim⟩
  obtain ⟨o⟩ := ne
  have ho : 0 < v o := lt_of_le_of_ne (nonneg o) (by
    intro he; apply coord o; rw [← he]; rfl)
  let cut : I → Set (ℤ × ℕ) := fun i => {p | p.1.toNat • v o ≤ p.2 • v i}
  have sep (i j : I) (h : v i < v j) : cut i ≠ cut j := by
    obtain ⟨m,n,hm,hn⟩ := cut_sep arch (v o) (v i) (v j) ho (nonneg i) h
      (fun n => total _ _ (root o) (by
        change n • ((v j).val.2 - (v i).val.2) = 0
        rw [root, root, sub_zero, smul_zero]))
    intro he
    have hj : ((m : ℤ), n) ∈ cut j := by simpa [cut] using hn
    rw [← he] at hj
    exact hm (by simpa [cut] using hj)
  apply big
  refine ⟨cut, fun i j he => ?_⟩
  by_contra hij
  have hne : v i ≠ v j := by
    intro h; apply coord i; rw [h]; exact off i j hij
  rcases total _ _ (root i) (root j) with h|h
  · exact sep i j (lt_of_le_of_ne h hne) he
  · exact sep j i (lt_of_le_of_ne h hne.symm) he.symm

theorem root_pair
    (arch : ∀ x y : G, (∀ n : ℕ, n • x ≤ y) → x ≤ 0)
    (big : ¬ ∃ f : I → Set (ℤ × ℕ), Function.Injective f)
    (mem : ∀ i : I, (Finsupp.single i (1 : ℚ), (0 : W I)) ∈ G)
    (closed : ∀ x : G, x.val.2 = 0 → (|x|).val.2 = 0)
    (pos : ∀ x : G, x.val.2 = 0 → (x⁺).val.2 = 0) :
    ∃ a b : G, (a.val.2 = 0 ∧ 0 < a) ∧ (b.val.2 = 0 ∧ 0 < b) ∧ a ⊓ b = 0 := by
  obtain ⟨x,hx,hl,hr⟩ := root_incomparable arch big mem closed
  refine ⟨x⁺, x⁻, ⟨pos x hx, ?_⟩, ⟨pos (-x) ?_, ?_⟩, posPart_inf_negPart_eq_zero x⟩
  · exact lt_of_le_of_ne (posPart_nonneg _) (fun he => hl (posPart_eq_zero.mp he.symm))
  · change -x.val.2 = 0
    rw [hx, neg_zero]
  · exact lt_of_le_of_ne (negPart_nonneg _) (fun he => hr (negPart_eq_zero.mp he.symm))

end Conrad
