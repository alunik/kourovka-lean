import K2179.Overlay

/-! From a product of arbitrarily many layers of regular requests to a
single-call finite-state family in one common free parameter. -/
namespace K2179.NormalForm
open K2179.Sep K2179.Layers K2179.Bridge K2179.Wandering

theorem regular_combined {ι : Type} [Finite ι] {U : ι → Code} {P : ι → Bits ≃ₜ Bits}
    (fp : ∀ i, FiniteState (P i)) (ru : ∀ i, Reg (U i)) (p : Word) :
    Reg (combined P U p) := by
  let V := fun i => outputs (P i) (suffixCode (U i) p)
  have rv : ∀ i, Reg (V i) := fun i => ((ru i).suffix p).outputs _ (fp i)
  let R := (i : ι) → ↥(Set.range (Sep.residual (V i)))
  have _fin (i : ι) : Finite ↥(Set.range (Sep.residual (V i))) := (rv i).to_subtype
  let read : R → Code := fun r => {a | ∃ i, a ∈ (r i).val}
  apply (Set.finite_range read).subset
  rintro _ ⟨w, rfl⟩
  exact ⟨fun i => ⟨Sep.residual (V i) w, w, rfl⟩, rfl⟩

theorem regular_inter {U V : Code} (hu : Reg U) (hv : Reg V) : Reg (U ∩ V) := by
  apply (hu.image2 (fun x y : Code => x ∩ y) hv).subset
  rintro _ ⟨w, rfl⟩
  exact ⟨_, ⟨w,rfl⟩, _, ⟨w,rfl⟩, rfl⟩

noncomputable def step (M : ℕ) (k : ℤ) (f : Insert.Pair) : Insert.Pair :=
  Insert.flip (decide (k < 0)) (power (move M f) k.natAbs)

theorem step_eval (M : ℕ) (k : ℤ) {f : Insert.Pair} (hf : Insert.Valid f) (x : Bits) :
    step M k f false x = (Insert.perm (move_valid M hf) ^ k) x := by
  let z := Insert.perm (move_valid M hf)
  have pos (n : ℕ) : (z ^ n) x = power (move M f) n false x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact (Function.iterate_succ_apply' _ _ _).symm
  have neg (n : ℕ) : (z⁻¹ ^ n) x = power (move M f) n true x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact (Function.iterate_succ_apply' _ _ _).symm
  cases k with
  | ofNat n =>
    change _ = (z ^ (n : ℤ)) x
    rw [zpow_natCast]
    exact (pos n).symm
  | negSucc n =>
    change _ = (z ^ Int.negSucc n) x
    rw [zpow_negSucc, ← inv_pow]
    rw [step, decide_eq_true (by omega : Int.negSucc n < 0)]
    exact (neg (n+1)).symm

def subcharts (D : Code) (u : D) := u.val

theorem disjoint {D : Code} (h : Free D) : Insert.Sep (subcharts D) := by
  intro a b x y he
  apply Subtype.ext
  apply h a a.property b b.property x y
  rw [front_eq, front_eq]
  exact he

noncomputable def combine (D : Code) (m : Word → ℤ) (M : ℕ) :=
  Insert.store (subcharts D) (fun u => step M (m u))

theorem single_call {D : Code} (fr : Free D) (reg : Reg D) {m : Word → ℤ} {M : ℕ}
    (hm : ∀ a, (m a).natAbs ≤ M) (levels : ∀ k, Reg {a | m a = k}) :
    Admissible (combine D m M) := by
  let J := ↥(Set.Icc (-(M : ℤ)) (M : ℤ))
  let tag : D → J := fun a => ⟨m a, by have := hm a; constructor <;> omega⟩
  have r (k : J) : Reg {w | ∃ a : D, tag a = k ∧ w = subcharts D a} := by
    have e : {w | ∃ a : D, tag a = k ∧ w = subcharts D a} = D ∩ {a | m a = k.val} := by
      ext a
      constructor
      · rintro ⟨v,h,rfl⟩
        exact ⟨v.property, congrArg Subtype.val h⟩
      · rintro ⟨ha, he⟩
        exact ⟨⟨a,ha⟩, Subtype.ext he, rfl⟩
    rw [e]
    exact regular_inter reg (levels _)
  apply Overlay.readout (disjoint fr) tag r (fun k => step M k.val)
  intro k
  have h := k.property
  change -(M : ℤ) ≤ k.val ∧ k.val ≤ (M : ℤ) at h
  exact admissible_signed M _ (by omega)


theorem reduce {ι : Type} [Finite ι] (P : ι → Bits ≃ₜ Bits) (U : ι → Code)
    (fp : ∀ i, FiniteState (P i)) (dp : ∀ i, DensePatches (P i))
    (fu : ∀ i, Free (U i)) (ru : ∀ i, Reg (U i))
    (sign : ι → ℤ) (hs : ∀ i, (sign i).natAbs ≤ 1) (l : List ι) (a : Word) :
    ∃ (r : Word) (T : Insert.Pair → Insert.Pair), Admissible T ∧
      ∀ (f : Insert.Pair) (hf : Insert.Valid f) (g : ι → Equiv.Perm Bits),
        (∀ i, Acts (suffixCode (U i) (a ++ r))
          (Insert.perm (move_valid l.length hf) ^ sign i) (g i)) →
        let G := fun i => (P i).toEquiv * g i * (P i).toEquiv⁻¹
        ∀ x, (l.map G).prod x = T f false x := by
  obtain ⟨r, ha⟩ := prepare fp dp fu ru a
  obtain ⟨m, hm, hr, he⟩ := aligned_product ha fp ru sign hs l
  let D := combined P U (a ++ r)
  refine ⟨r, combine D m l.length, single_call ha.2 (regular_combined fp ru _) hm hr, ?_⟩
  intro f hf g hg G x
  have h := he _ g hg
  by_cases hit : ∃ w ∈ D, ∃ y, x = front w y
  · obtain ⟨w, hw, y, rfl⟩ := hit
    rw [h.1 w hw y, front_eq, front_eq, ← step_eval _ _ hf]
    exact (Insert.pack_in (disjoint ha.2) (fun u => step l.length (m u) f)
      false ⟨w,hw⟩ y).symm
  · rw [h.2 x hit]
    have ho : ¬ Insert.Hit (subcharts D) x := by
      rintro ⟨u,y,hy⟩
      exact hit ⟨u.val, u.property, y, hy.trans (front_eq _ _).symm⟩
    exact (Insert.pack_out ho (fun u => step l.length (m u) f) false).symm

#print axioms reduce
end K2179.NormalForm
