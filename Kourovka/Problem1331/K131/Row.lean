import K131.Defs
open Equiv
noncomputable section
namespace K131
variable {X : Type} [Fintype X]

theorem max_weight (H : PG X) {u : X} (hu : Largest H u) :
    Fintype.card X ≤ wt H u * rk H := by
  classical
  let C := Set.range (Orb H)
  have hC (c : C) : Nat.card c.val ≤ wt H u := by
    obtain ⟨x, hx⟩ := c.property
    rw [← hx]
    exact hu x
  let b : X → (Σ c : C, c.val) := fun x =>
    ⟨⟨Orb H x, x, rfl⟩, x, 1, H.one_mem, rfl⟩
  have hb : Function.Injective b := fun _ _ e =>
    congrArg (fun p : (Σ c : C, c.val) => p.2.val) e
  calc
    Fintype.card X ≤ Fintype.card (Σ c : C, c.val) := Fintype.card_le_of_injective b hb
    _ = ∑ c : C, Fintype.card c.val := Fintype.card_sigma
    _ ≤ ∑ _ : C, wt H u := Finset.sum_le_sum fun c _ => by
      simpa only [Nat.card_eq_fintype_card] using hC c
    _ = _ := by simp [rk, C, Nat.card_eq_fintype_card, mul_comm]

def row (a u : X) (s : ℕ) : Fin (s+1) → X :=
  Fin.cons a (fun _ => u)

omit [Fintype X] in
theorem row_unique {a u : X} (hne : u ≠ a) (s : ℕ) (j : Fin (s+1))
    (h : row a u s j = a) : j = 0 := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i => simp [row, hne] at h

theorem row_lower (H : PG X) (a u : X) (s : ℕ) :
    wt H u ^ s ≤ wt (W H (Fin (s+1))) (row a u s) := by
  classical
  have mem (v : Fin s → Orb H u) :
      (Fin.cons a (fun j => (v j).val) : Fin (s+1) → X) ∈
        Orb (W H (Fin (s+1))) (row a u s) := by
    have hh (j : Fin s) : ∃ g ∈ H, g u = (v j).val := (v j).property
    choose f hf he using hh
    let k : Fin (s+1) → Perm X := Fin.cons 1 f
    have hk (j : Fin (s+1)) : k j ∈ H := by
      cases j using Fin.cases with
      | zero => simp [k]
      | succ i => simpa [k] using hf i
    refine ⟨_, act_mem 1 hk, ?_⟩
    funext j
    change k j (row a u s j) = _
    cases j using Fin.cases with
    | zero => simp [k, row]
    | succ i => simp [k, row, he]
  let inj (v : Fin s → Orb H u) : Orb (W H (Fin (s+1))) (row a u s) := ⟨_, mem v⟩
  have hi : Function.Injective inj := by
    intro v v' hv
    funext j
    apply Subtype.ext
    simpa [inj] using congrFun (congrArg Subtype.val hv) j.succ
  simpa only [Nat.card_fun, Nat.card_fin, wt] using Nat.card_le_card_of_injective _ hi

theorem row_upper (H : PG X) (a u : X) (s : ℕ) (fix : ∀ g ∈ H, g a = a) :
    wt (W H (Fin (s+1))) (row a u s) ≤ (s+1) * Fintype.card X ^ s := by
  classical
  let T := Orb (W H (Fin (s+1))) (row a u s)
  have ex (v : T) : ∃ i, v.val i = a := by
    obtain ⟨v,g,⟨σ,f,hf,hg⟩,rfl⟩ := v
    refine ⟨σ.symm 0, ?_⟩
    change g (row a u s) (σ.symm 0) = a
    rw [hg]
    simpa only [Equiv.apply_symm_apply, row, Fin.cons_zero] using fix (f (σ.symm 0)) (hf _)
  choose idx hidx using ex
  let enc (v : T) : Fin (s+1) × (Fin s → X) :=
    (idx v, fun j => v.val (Equiv.swap 0 (idx v) j.succ))
  have hi : Function.Injective enc := by
    intro v v' h
    have hid : idx v = idx v' := congrArg Prod.fst h
    have ht : (fun j : Fin s => v.val (Equiv.swap 0 (idx v) j.succ)) =
        fun j => v'.val (Equiv.swap 0 (idx v') j.succ) := congrArg Prod.snd h
    rw [← hid] at ht
    apply Subtype.ext
    funext i
    obtain ⟨j, rfl⟩ := (Equiv.swap 0 (idx v)).surjective i
    cases j using Fin.cases with
    | zero => rw [Equiv.swap_apply_left, hidx, hid, hidx]
    | succ j => exact congrFun ht j
  simpa only [Fintype.card_prod, Fintype.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_fin, wt, T] using Nat.card_le_card_of_injective enc hi
end K131
