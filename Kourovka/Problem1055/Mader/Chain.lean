import Mader.Basic

set_option autoImplicit false
universe u
namespace Mader

variable {A : Type u} [AddCommGroup A] {p : ℕ}

/-- Separation gives uniqueness of the total of a series with prescribed terms. -/
private theorem total_unique {B : ℕ → AddSubgroup A}
    (sep : ∀ a : A, (∀ n, a ∈ B n) → a = 0) {b x y : ℕ → A}
    (hx : ∀ n, x n ∈ B n) (rx : ∀ n, x n = b n + x (n+1))
    (hy : ∀ n, y n ∈ B n) (ry : ∀ n, y n = b n + y (n+1)) :
    x 0 = y 0 := by
  apply sub_eq_zero.mp
  apply sep
  intro n
  have constant : x 0 - y 0 = x n - y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih, rx n, ry n, add_sub_add_left_eq_sub]
  rw [constant]
  exact (B n).sub_mem (hx n) (hy n)

/-- Summing arbitrary translates of one nonzero element from each subgroup
would give an equivariant map nonzero on every coordinate. -/
theorem no_chain (hs : EndoSlender A) : ¬ CompleteChain p A := by
  rintro ⟨B, nonzero, down, _, stable, sep, complete⟩
  let b (n : ℕ) := (nonzero n).choose
  have hb (n : ℕ) : b n ∈ B n := (nonzero n).choose_spec.1
  have nb (n : ℕ) : b n ≠ 0 := (nonzero n).choose_spec.2
  have sol (x : Seq A) := complete (fun i => x i (b i))
    (fun i => stable i (x i) _ (hb i))
  let z (x : Seq A) := (sol x).choose
  have hz (x : Seq A) : ∀ i, z x i ∈ B i := (sol x).choose_spec.1
  have recz (x : Seq A) : ∀ i, z x i = x i (b i) + z x (i+1) :=
    (sol x).choose_spec.2
  let h : Map A :=
    { toFun := fun x => z x 0
      map_zero' := by
        refine total_unique (y := fun _ => 0) sep (hz 0) (recz 0)
          (fun i => (B i).zero_mem) ?_
        intro i
        simp
      map_add' := by
        intro x y
        refine total_unique (y := fun i => z x i + z y i) sep (hz (x+y)) (recz (x+y))
          (fun i => (B i).add_mem (hz x i) (hz y i)) ?_
        intro i
        rw [recz x i, recz y i]
        exact add_add_add_comm _ _ _ _ }
  have he : Equivariant h := by
    intro g x
    refine total_unique (y := fun i => g (z x i)) sep (hz _) (recz _)
      (fun i => stable i g _ (hz x i)) ?_
    intro i
    rw [recz x i, map_add]
    rfl
  obtain ⟨n, hn⟩ := hs h he
  let e : Seq A := fun i => if i = n then AddMonoidHom.id A else 0
  have te : Tail n e := fun i hi => by simp [e, Nat.ne_of_lt hi]
  have on_e : h e = b n := by
    let y (i : ℕ) := if i ≤ n then b n else 0
    have mem (i : ℕ) : y i ∈ B i := by
      by_cases hi : i ≤ n
      · have incl : ∀ j ≥ i, B j ≤ B i := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => exact le_rfl
          | succ j _ ih => exact le_trans (down j) ih
        simpa [y, hi] using incl n hi (hb n)
      · simp [y, hi]
    have step (i : ℕ) : y i = e i (b i) + y (i+1) := by
      rcases Nat.lt_trichotomy i n with hi | rfl | hi
      · simp [y, e, Nat.ne_of_lt hi, Nat.le_of_lt hi, Nat.succ_le_of_lt hi]
      · simp [y, e]
      · simp [y, e, Nat.ne_of_gt hi, Nat.not_le_of_gt hi,
          Nat.not_le_of_gt (Nat.lt_succ_of_lt hi)]
    have h0 := total_unique sep (hz e) (recz e) mem step
    exact h0.trans (ite_eq_left (Nat.zero_le n))
  exact nb n (on_e.symm.trans (hn e te))

/-- A sequence of elements supported in successively later tails can be
summed coordinatewise. Each coordinate sees only finitely many terms. -/
private theorem sum_tails (t : ℕ → Seq A) (ht : ∀ n, Tail n (t n)) :
    ∃ w : ℕ → Seq A, (∀ n, Tail n (w n)) ∧ ∀ n, w n = t n + w (n+1) := by
  let w : ℕ → Seq A := fun n j =>
    (∑ i ∈ Finset.range (j+1), t i j) - ∑ i ∈ Finset.range n, t i j
  refine ⟨w, ?_, ?_⟩
  · intro n j hj
    apply sub_eq_zero.mpr
    refine Finset.sum_subset (Finset.range_mono hj) ?_
    intro i _ hi
    exact ht i j (by have := Finset.mem_range.not.mp hi; omega)
  · intro n
    funext j
    change w n j = t n j + w (n+1) j
    unfold w
    rw [Finset.sum_range_succ _ n, ← sub_sub, add_sub_cancel]

/-- The images of the tails give a complete descending chain. If it is
not separated, a nonzero common value witnesses the other obstruction. -/
theorem common_of_failure (hf : ¬ SocleSlender p A) (hc : ¬ CompleteChain p A) :
    Common p A := by
  classical
  by_contra no
  apply hf
  intro h he hp
  by_contra hn
  apply hc
  let B : ℕ → AddSubgroup A := fun n =>
    { carrier := {a | ∃ x : Seq A, Tail n x ∧ h x = a}
      zero_mem' := ⟨0, fun _ _ => rfl, map_zero h⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x+y, fun i hi => by simp [hx i hi, hy i hi], map_add h x y⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, fun i hi => by simp [hx i hi], map_neg h x⟩ }
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    by_contra all_zero
    apply hn
    refine ⟨n, ?_⟩
    intro x hx
    by_contra ne
    exact all_zero ⟨h x, ⟨x, hx, rfl⟩, ne⟩
  · rintro n _ ⟨x, hx, rfl⟩
    exact ⟨x, fun i hi => hx i (Nat.lt_succ_of_lt hi), rfl⟩
  · rintro n _ ⟨x, _, rfl⟩
    exact hp x
  · rintro n g _ ⟨x, hx, rfl⟩
    refine ⟨fun i => g.comp (x i), ?_, he g x⟩
    intro i hi
    simp [hx i hi]
  · intro a ha
    by_contra ne
    exact no ⟨h, a, he, hp, ne, ha⟩
  · intro b hb
    have pre (n : ℕ) : ∃ x : Seq A, Tail n x ∧ h x = b n := hb n
    let t (n : ℕ) := (pre n).choose
    have ht (n : ℕ) : Tail n (t n) := (pre n).choose_spec.1
    have eq (n : ℕ) : h (t n) = b n := (pre n).choose_spec.2
    obtain ⟨w, hw, step⟩ := sum_tails t ht
    refine ⟨fun n => h (w n), fun n => ⟨w n, hw n, rfl⟩, ?_⟩
    intro n
    change h (w n) = b n + h (w (n+1))
    rw [step n, map_add, eq n]

end Mader
