import K937.ChainFinite

/-! A tower of finite quotients of a countable product of finite 2-groups. -/

namespace K937

namespace Chain

variable {P : Type} [Group P]

/-- Convert a filtration by normal subgroups into its corresponding tower. -/
theorem of_filtration [TopologicalSpace P] (D : ℕ → Subgroup P)
    (init : D 0 = ⊤) (norm : ∀ n, (D n).Normal)
    (idx : ∀ n, (D n).FiniteIndex) (opn : ∀ n, IsOpen (D n : Set P))
    (dec : ∀ n, D (n+1) ≤ D n) (bd : ∀ n, (D (n+1)).relIndex (D n) ≤ 2)
    (triv : ∀ x : P, (∀ n, x ∈ D n) → x = 1) : Nonempty (Chain P) := by
  have le (n : ℕ) : D (n+1) ≤ (QuotientGroup.mk' (D n)).ker := by
    rw [QuotientGroup.ker_mk']
    exact dec n
  refine ⟨{
    H := fun n => P ⧸ D n
    grp := fun n => inferInstance
    fin := fun n => inferInstance
    zero := ?_
    proj := fun n => QuotientGroup.mk' (D n)
    onto := fun n => QuotientGroup.mk'_surjective (D n)
    op := ?_
    step := fun n => QuotientGroup.lift (D (n+1)) (QuotientGroup.mk' (D n)) (le n)
    compat := fun _ _ => rfl
    small := ?_
    sep := ?_ }⟩
  · rw [init]
    exact QuotientGroup.subsingleton_quotient_top
  · intro n
    simpa only [QuotientGroup.ker_mk'] using opn n
  · intro n
    have hr := Subgroup.relIndex_ker (D n) (QuotientGroup.mk' (D (n+1)))
    rw [QuotientGroup.ker_mk'] at hr
    simp only [QuotientGroup.ker_lift, QuotientGroup.ker_mk', ← hr]
    have hpos : 0 < (D (n+1)).relIndex (D n) := Subgroup.index_pos
    have := bd n
    omega
  · intro x hx
    exact triv x (fun n => (QuotientGroup.eq_one_iff x).mp (hx n))

/-- At time n exactly the first n constraints have been imposed. -/
private def cuts (K : ℕ → Subgroup P) : ℕ → Subgroup P
  | 0 => ⊤
  | n+1 => cuts K n ⊓ K n

private lemma cuts_le (K : ℕ → Subgroup P) (n : ℕ) : cuts K (n+1) ≤ cuts K n :=
  inf_le_left

end Chain

open Chain

/-- Interleave the normal series of all coordinates. For fixed i the values
of Nat.pair i j increase with j, so earlier constraints are already in force. -/
theorem chain_exists (A : ℕ → Type) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
    (hp : ∀ i, IsPGroup 2 (A i)) : Nonempty (Chain (∀ i, A i)) := by
  choose D h0 hn hs hb using fun i => Chain.series (hp i) ⊥
  let task (i j : ℕ) := (D i (j+1)).comap (Pi.evalMonoidHom A i)
  let K (n : ℕ) := task (Nat.unpair n).1 (Nat.unpair n).2
  have pair (i j : ℕ) : K (Nat.pair i j) = task i j := by simp [K]
  have imposed (i j : ℕ) :
      cuts K (Nat.pair i j + 1) ≤ task i j := by
    rw [cuts, pair]
    exact inf_le_right
  have earlier (i j : ℕ) :
      cuts K (Nat.pair i j) ≤ (D i j).comap (Pi.evalMonoidHom A i) := by
    cases j with
    | zero => simp [h0]
    | succ j =>
      exact (antitone_nat_of_succ_le (cuts_le K)
        (Nat.pair_lt_pair_right i (Nat.lt_succ_self j))).trans (imposed i j)
  refine Chain.of_filtration (cuts K) rfl ?_ ?_ ?_ (cuts_le K) ?_ ?_
  · intro n
    induction n with
    | zero => rw [cuts]; infer_instance
    | succ n ih =>
      rw [cuts]
      have : (K n).Normal := by unfold K task; infer_instance
      infer_instance
  · intro n
    induction n with
    | zero => rw [cuts]; infer_instance
    | succ n ih =>
      rw [cuts]
      have : (K n).FiniteIndex := by unfold K task; infer_instance
      infer_instance
  · intro n
    induction n with
    | zero => exact isOpen_univ
    | succ n ih =>
      exact ih.inter ((isOpen_discrete (D (Nat.unpair n).1 ((Nat.unpair n).2 + 1) :
          Set (A (Nat.unpair n).1))).preimage (continuous_apply (Nat.unpair n).1))
  · intro n
    obtain ⟨⟨i, j⟩, rfl⟩ := Nat.pairEquiv.surjective n
    change (cuts K (Nat.pair i j + 1)).relIndex (cuts K (Nat.pair i j)) ≤ 2
    rw [cuts, pair, Subgroup.inf_relIndex_left]
    unfold task
    rw [Subgroup.relIndex_comap]
    refine le_trans (Subgroup.relIndex_le_of_le_right
      (Subgroup.map_le_iff_le_comap.mpr (earlier i j)) ?_) (hs i j)
    exact Subgroup.index_ne_zero
  · intro x hx
    funext i
    obtain ⟨m, hm⟩ := hb i
    have hmem : x i ∈ D i m := earlier i m (hx _)
    rw [hm] at hmem
    exact hmem

end K937
