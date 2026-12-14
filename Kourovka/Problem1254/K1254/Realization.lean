import K1254.Compare
import K1254.Arithmetic

/-! The families of real comparisons forced by an abelian realization. -/
noncomputable section
namespace K1254
variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

structure Rep (Φ : CSub (Gr Idx) ≃o CSub A) where
  a : Idx → A
  nn : ∀ i, 0 ≤ a i
  mem : ∀ i w, gen i ∈ (stab w).1 ↔ a i ∈ (Φ (stab w)).1

theorem realized (Φ : CSub (Gr Idx) ≃o CSub A) : Nonempty (Rep Φ) := by
  choose a ha h using fun i : Idx => transfer Φ (gen i) (gen_nn i)
  exact ⟨⟨a, ha, fun i w => h i (stab w)⟩⟩

namespace Rep
variable {Φ : CSub (Gr Idx) ≃o CSub A} (u : Rep Φ) {i j : Idx}

def test (i j : Idx) (p : ℕ) : Probe Φ ((p+1) • u.a i) (u.a j) :=
  probe Φ _ _

def f (i j : Idx) (p : ℕ) : ℝ → ℝ → ℝ := (u.test i j p).F i j

omit [IsOrderedAddMonoid A] in
theorem coord (w : Idx → W) (l : Idx) (q : ℝ) (h : w l = R q) (hq : 0 ≤ q) :
    u.a l ∈ (Φ (stab w)).1 ↔ q = 0 := by
  have hw : 0 ≤ w l := by
    rw [h, W.le_iff]
    rcases hq.eq_or_lt with e|e
    · exact Or.inr ⟨e, fun _ => le_rfl⟩
    exact Or.inl e
  rw [← u.mem, gen_stab w l hw, h]
  simp [Fix]

theorem good (hij : i ≠ j) (p : ℕ) : Good (u.f i j p) := by
  have hn := nsmul_nonneg (u.nn i) (p+1)
  apply (u.test i j p).good
  · apply ((u.test i j p).F_pos _ _ _ _).mpr
    apply pos_nonmem _ _ _ hn (u.nn j)
    · intro m
      exact one_ne_zero ((u.coord _ i 1 (by simp [line, pair]) zero_le_one).mp
        (cancel_mem _ _ p m))
    · exact (u.coord _ j 0 (by simp [line, pair, hij.symm]) le_rfl).mpr rfl
  · apply ((u.test i j p).F_neg _ _ _ _).mpr
    apply pos_nonmem _ _ _ (u.nn j) hn
    · exact fun m => one_ne_zero
        ((u.coord _ j 1 (by simp [line, pair, hij.symm]) zero_le_one).mp m)
    · exact (Φ (stab (line i j 0 1))).1.nsmul_mem ((u.coord (line i j 0 1) i 0 (by simp [line, pair]) le_rfl).mpr rfl) _

theorem monotone (i j : Idx) (r z : ℝ) (p : ℕ) (h : 0 < u.f i j 0 r z) :
    0 < u.f i j p r z := by
  apply ((u.test i j p).F_pos _ _ _ _).mpr
  apply pos_nonmem_succ _ _ _ p (u.nn i)
  simpa using ((u.test i j 0).F_pos i j r z).mp h

theorem unique (i j : Idx) (r z : ℝ) (hr : 0 < r) (p q : ℕ)
    (h : u.f i j p r z = 0) (k : u.f i j q r z = 0) : p = q := by
  apply ties_unique (Φ (stab (line i j r z))) (u.a i) (u.a j) p q
  · exact fun m => hr.ne' ((u.coord _ i r (by simp [line,pair]) hr.le).mp m)
  · exact ((u.test i j p).tie _).mp (((u.test i j p).F_tie _ _ _ _).mp h)
  · exact ((u.test i j q).tie _).mp (((u.test i j q).F_tie _ _ _ _).mp k)

def deps (i j : Idx) : Set Idx :=
  ⋃ p : ℕ, (u.test i j p).pos.used ∪ (u.test i j p).neg.used

theorem countable (i j : Idx) : (u.deps i j).Countable :=
  Set.countable_iUnion fun _ => (T.count _).union (T.count _)

theorem misses {k : Idx} (h : k ∉ u.deps i j) (p : ℕ) :
    k ∉ (u.test i j p).pos.used ∧ k ∉ (u.test i j p).neg.used :=
  ⟨fun e => h (Set.mem_iUnion.mpr ⟨p,Or.inl e⟩),
   fun e => h (Set.mem_iUnion.mpr ⟨p,Or.inr e⟩)⟩
end Rep
end K1254
