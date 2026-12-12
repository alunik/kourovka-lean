import Cartesian.State
import Mathlib.Algebra.Group.Pi.Lemmas

set_option autoImplicit false
universe u
namespace Cartesian
namespace Diagonal

/-- Solve all the equations one coordinate at a time. Irrelevant coordinates
are filled with the identity before applying each level's transition. -/
theorem simultaneous (A : ℕ → Family.{u})
    (T : ∀ n, (A (n+1)).total → (A n).total)
    (lower : ∀ n i y z, (∀ j, (A (n+1)).rank j < (A n).rank i → y j = z j) →
      T n y i = T n z i) :
    ∃ x : ∀ n, (A n).total, ∀ n, x n = T n (x (n+1)) := by
  classical
  let I := Σ n, (A n).ι
  let B : I → Type u := fun p => (A p.1).G p.2
  let r : I → Ordinal.{u} := fun p => (A p.1).rank p.2
  let R : I → I → Prop := fun p q => r p < r q
  have wf : WellFounded R := InvImage.wf r wellFounded_lt
  let step : ∀ p : I, (∀ q : I, R q p → B q) → B p :=
    fun p prev => T p.1 (fun j =>
      if h : R ⟨p.1+1, j⟩ p then prev ⟨p.1+1, j⟩ h else 1) p.2
  refine ⟨fun n i => wf.fix (C := B) step ⟨n, i⟩, ?_⟩
  intro n
  funext i
  refine (WellFounded.fix_eq (C := B) wf step ⟨n, i⟩).trans ?_
  dsimp only [step]
  apply lower n i
  intro j hj
  exact dite_eq_left (show R ⟨n+1, j⟩ ⟨n, i⟩ from hj)

theorem map_iter {G K : Type u} [Group G] [Group K] (f : G →* K)
    (a x : G) (d : ℕ) : f ((w a)^[d] x) = (w (f a))^[d] (f x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [w, map_mul, map_inv] at ih ⊢
    rw [ih]

variable {S : Type u} [Group S]

/-- Evaluate at a single index after iteration in the full product. -/
theorem coord_iter (A : Family.{u}) (i : A.ι) (a x : A.total) (d : ℕ) :
    ((w a)^[d] x) i = (w (a i))^[d] (x i) :=
  map_iter (Pi.evalMonoidHom A.G i) a x d

/-- The iteration makes every solution live in the prescribed subgroup,
even before checking membership at any later level. -/
theorem equations (X : ℕ → State S) (L : ∀ n, Link (X n) (X (n+1)))
    (a c : ∀ n, (X n).H) :
    ∃ u : ∀ n, (X n).H, ∀ n k,
      (X n).f (u n) k = (X n).f (c n) k *
        (w ((X n).f (a n) k))^[(X n).d+1] ((X (n+1)).f (u (n+1)) k) := by
  let T : ∀ n, (X (n+1)).A.total → (X n).A.total :=
    fun n y => (c n).val * (w (a n).val)^[(X n).d+1] ((L n).Q y)
  have lower (n : ℕ) (i : (X n).A.ι) (y z : (X (n+1)).A.total)
      (h : ∀ j, (X (n+1)).A.rank j < (X n).A.rank i → y j = z j) :
      T n y i = T n z i := by
    dsimp only [T, Pi.mul_apply]
    rw [coord_iter (X n).A i, coord_iter (X n).A i, (L n).lower i y z h]
  obtain ⟨x, hx⟩ := simultaneous (fun n => (X n).A) T lower
  have mem (n : ℕ) : x n ∈ (X n).H := by
    rw [hx n]
    exact (X n).H.mul_mem (c n).property ((X n).depth (a n) (w (a n).val ((L n).Q (x (n+1)))))
  let u (n : ℕ) : (X n).H := ⟨x n, mem n⟩
  let v (n : ℕ) : (X n).H := ⟨(L n).Q (u (n+1)).val, (L n).mem (u (n+1))⟩
  have recu (n : ℕ) : u n = c n * (w (a n))^[(X n).d+1] (v n) := by
    apply Subtype.ext
    change x n = (c n).val * (X n).H.subtype ((w (a n))^[(X n).d+1] (v n))
    rw [map_iter]
    exact hx n
  refine ⟨u, ?_⟩
  intro n k
  have hv : (X n).f (v n) = (X (n+1)).f (u (n+1)) := (L n).compat _
  rw [recu n, map_mul, map_iter, hv, Pi.mul_apply]
  exact congrArg ((X n).f (c n) k * ·) (map_iter (Pi.evalMonoidHom (fun _ : ℕ => S) k) _ _ _)

end Diagonal

/-- Every infinite chain would give a single eventually constant sequence
alternating between two distinct values at strictly increasing indices. -/
theorem no_chain {S : Type u} [Group S] (s : Seed S) (X : ℕ → State S)
    (L : ∀ n, Link (X n) (X (n+1))) : False := by
  let e (n : ℕ) : S := if n % 2 = 0 then s.b else 1
  have fixed (n : ℕ) : w s.t (e n) = e n := by
    unfold e
    split
    · exact s.fixed
    · simp [w]
  have kill (d : ℕ) (y : S) : (w 1)^[d+1] y = 1 := by
    rw [Function.iterate_succ_apply, show w (1 : S) y = 1 by simp [w]]
    exact Function.iterate_fixed (by simp [w]) d
  have after (n : ℕ) : ∃ a, (X n).f a = fun k => if (X n).m < k then s.t else 1 := by
    apply (X n).full
    · exact ⟨s.t, (X n).m + 1, fun _ h => ite_eq_left h⟩
    · exact fun _ h => ite_eq_right (not_lt_of_ge h.le)
  have pulse (n : ℕ) : ∃ c, (X n).f c = fun k => if k = (X n).m then e n else 1 := by
    apply (X n).full
    · exact ⟨1, (X n).m + 1, fun _ h => ite_eq_right (Nat.ne_of_gt h)⟩
    · exact fun _ h => ite_eq_right h.ne
  choose a ha using after
  choose c hc using pulse
  obtain ⟨u, hu⟩ := Diagonal.equations X L a c
  have mono : StrictMono (fun n => (X n).m) :=
    strictMono_nat_of_lt_succ fun n => (L n).lt
  have diag (n i : ℕ) (hi : i ≤ n) : (X i).f (u i) (X n).m = e n := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [hu, ha, hc]
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), kill, mul_one]
    | of_succ i hi ih =>
      have lt : (X i).m < (X n).m := mono hi
      rw [hu, ha, hc]
      dsimp only
      rw [ite_eq_right lt.ne', ite_eq_left lt, ih, one_mul]
      exact Function.iterate_fixed (fixed n) _
  obtain ⟨N, hN⟩ := (X 0).ev (u 0)
  have stable (n : ℕ) (h : N ≤ n) : e n = (X 0).p (u 0) :=
    (diag n 0 (Nat.zero_le _)).symm.trans (hN _ (h.trans (mono.id_le n)))
  have equal := (stable (N+N) (by omega)).trans (stable (N+N+1) (by omega)).symm
  unfold e at equal
  rw [ite_eq_left (show (N+N) % 2 = 0 by omega),
    ite_eq_right (show ¬ (N+N+1) % 2 = 0 by omega)] at equal
  exact s.ne equal

end Cartesian
