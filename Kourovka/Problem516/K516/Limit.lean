import K516.Basic

noncomputable section
namespace K516
namespace Chain
variable {A : ℕ → Type} [∀ i, Group (A i)] (u : ∀ i, A i →* A (i+1))

def go (i k : ℕ) (h : i ≤ k) : A i →* A k :=
  Nat.leRecOn (C := fun j => A i →* A j) h (fun {j} g => (u j).comp g) (MonoidHom.id _)

@[simp] theorem go_self (i : ℕ) : go u i i le_rfl = MonoidHom.id _ := Nat.leRecOn_self _

theorem go_succ (i k : ℕ) (h : i ≤ k) :
    go u i (k+1) (Nat.le.step h) = (u k).comp (go u i k h) :=
  Nat.leRecOn_succ h _

instance directed : DirectedSystem A (fun i k h => ⇑(go u i k h)) where
  map_self := by intro i x; simp
  map_map := by
    intro k j i hij hjk x
    induction k, hjk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [go_succ u j k hk, go_succ u i k (hij.trans hk), MonoidHom.comp_apply,
        MonoidHom.comp_apply, ih]

theorem go_inj (hu : ∀ i, Function.Injective (u i)) (i k : ℕ) (h : i ≤ k) :
    Function.Injective (go u i k h) := by
  induction k, h using Nat.le_induction with
  | base => rw [go_self]; exact Function.injective_id
  | succ k h ih => rw [go_succ u i k h]; exact (hu _).comp ih

abbrev Lim := DirectLimit A (go u)

def inc (i : ℕ) : A i →* Lim u where
  toFun x := ⟦⟨i,x⟩⟧
  map_one' := (DirectLimit.one_def (f := go u) i).symm
  map_mul' a b := (DirectLimit.mul_def (f := go u) i a b).symm

theorem inc_inj (hu : ∀ i, Function.Injective (u i)) (i : ℕ) :
    Function.Injective (inc u i) := DirectLimit.mk_injective (go u) (go_inj u hu) i

theorem compat (i : ℕ) (a : A i) : inc u (i+1) (u i a) = inc u i a := by
  have h := DirectLimit.mk_apply (f := go u) i (i+1) a (Nat.le_succ _)
  rw [go_succ u i i le_rfl, go_self] at h
  exact h

theorem mono : Monotone fun i => (inc u i).range := by
  intro i k hik z hz
  obtain ⟨x, rfl⟩ := hz
  exact ⟨go u i k hik x, DirectLimit.mk_apply (f := go u) i k x hik⟩

theorem fin_range (s : Finset (Lim u)) : ∃ i, (s : Set (Lim u)) ⊆ (inc u i).range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨k, b, hb⟩ := DirectLimit.exists_eq_mk (go u) a
    refine ⟨max i k, ?_⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset (mono u (le_max_right i k) (show a ∈ (inc u k).range from
      ⟨b, hb.symm⟩)) (fun z hz => mono u (le_max_left i k) (hi hz))

theorem locallyLinear (hu : ∀ i, Function.Injective (u i)) (hl : ∀ i, ComplexLinear (A i)) :
    LocallyLinear (Lim u) := by
  intro H hH
  obtain ⟨s, hs⟩ := Subgroup.isMulFG_iff.mp hH
  obtain ⟨i, hi⟩ := fin_range u s
  have h : H ≤ (inc u i).range := by rw [← hs]; exact (Subgroup.closure_le _).mpr hi
  obtain ⟨n, f, hf⟩ := hl i
  let e := (MonoidHom.ofInjective (inc_inj u hu i)).symm
  exact ⟨n, f.comp (e.toMonoidHom.comp (Subgroup.inclusion h)),
    hf.comp (e.injective.comp (Subgroup.inclusion_injective h))⟩

theorem countable [∀ i, Countable (A i)] : Countable (Lim u) := by
  let m : (Σ i, A i) → Lim u := fun x => inc u x.1 x.2
  have hm : Function.Surjective m := by
    intro a
    obtain ⟨k, b, hb⟩ := DirectLimit.exists_eq_mk (go u) a
    exact ⟨⟨k,b⟩, hb.symm⟩
  exact hm.countable

end Chain
end K516
