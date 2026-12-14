import K20111.AverageNodes

/-! The translations indexed by a finite vector space. Every translation
is a cube, so perturbing the first coordinate has a higher-order effect. -/

noncomputable section
namespace K20111.Average
open MvPowerSeries Finset

abbrev Idx (l : ℕ) := Fin l → k

variable {i : Bool} {m l n : ℕ}

lemma card_idx (l : ℕ) : l < Fintype.card (Idx l) := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact Nat.lt_pow_self (by decide)

def seed (i : Bool) (m : ℕ) (u : Idx l) : R :=
  ∑ a, C (u a) * X i ^ (m + a.val)

def step (i : Bool) (m : ℕ) (u : Idx l) : R := seed i m u ^ 3

lemma seed_deep (i : Bool) (m : ℕ) (u : Idx l) : O m (seed i m u) :=
  osum fun a _ => ((ox i (m + a.val)).mul_left (C (u a))).mono (by omega)

lemma step_deep (i : Bool) (m : ℕ) (u : Idx l) : O m (step i m u) :=
  ((seed_deep i m u).pow 3).mono (by omega)

lemma lead_step (i : Bool) (hm : 2 ≤ m) {u : Idx l} (hu : u ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ c : k, c ≠ 0 ∧ Lead i n c (step i m u) := by
  let s := univ.filter fun a => u a ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image s Fin.val hs
  have hlead : Lead i (m + a.val) (u a) (seed i m u) := by
    unfold Lead seed
    rw [← Finset.sum_erase_eq_sub (mem_univ a)]
    apply osum
    intro b hb
    have hba := (mem_erase.mp hb).1
    by_cases hz : u b = 0
    · rw [hz, map_zero, zero_mul]; exact O.zero _
    have h₂ := hmin b (mem_filter.mpr ⟨mem_univ _, hz⟩)
    have hne : b.val ≠ a.val := fun h => hba (Fin.ext h)
    exact ((ox i (m+b.val)).mul_left _).mono (by omega)
  exact ⟨_, by omega, _, pow_ne_zero 3 (mem_filter.mp ha).2, hlead.cube⟩

lemma step_sub (i : Bool) (m : ℕ) (u v : Idx l) :
    step i m (u-v) = step i m u - step i m v := by
  unfold step seed
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, cube_sub]

def node (i : Bool) (m : ℕ) (u : Idx l) : R := X (!i) + step i m u

lemma node_deep (i : Bool) (hm : 2 ≤ m) (u : Idx l) : O 1 (node i m u) :=
  (O.X _).add ((step_deep i m u).mono (by omega))

lemma node_inj (i : Bool) (hm : 2 ≤ m) (l : ℕ) :
    Function.Injective (node i m (l := l)) := by
  intro u v h
  by_contra hne
  obtain ⟨n, _, c, hc, hlead⟩ := lead_step i hm (sub_ne_zero.mpr hne)
  apply hlead.ne hc
  rw [step_sub, sub_eq_zero]
  exact add_left_cancel h

def disc (i : Bool) (m l : ℕ) : R :=
  ∏ u ∈ (Finset.univ : Finset (Idx l)).erase 0, step i m u

lemma lead_disc (i : Bool) (hm : 2 ≤ m) (l : ℕ) :
    ∃ L : ℕ, Fintype.card (Idx l) - 1 ≤ L ∧
      ∃ c : k, c ≠ 0 ∧ Lead i L c (disc i m l) := by
  have U := lead_prod (univ.erase (0 : Idx l)) (step i m)
    (fun _ hu => lead_step i hm (mem_erase.mp hu).1)
  rwa [card_erase_of_mem (mem_univ _), card_univ] at U

lemma balance_node (i : Bool) (m l : ℕ) :
    Balanced (node i m) (fun _ => 1) (univ : Finset (Idx l)) (disc i m l) := by
  intro u _
  rw [one_mul]
  refine prod_equiv (Equiv.subLeft u) ?_ ?_
  · intro v
    change v ∈ univ.erase u ↔ u-v ∈ univ.erase 0
    simp [sub_eq_zero, ne_comm]
  · intro v _
    change node i m u - node i m v = step i m (u-v)
    rw [step_sub, node, node, add_sub_add_left_eq_sub]

lemma trace_short (i : Bool) (hm : 2 ≤ m) (hn : n < Fintype.card (Idx l)) :
    ∑ u : Idx l, node i m u ^ n =
      if Fintype.card (Idx l) = n + 1 then disc i m l else 0 := by
  simpa [one_mul] using (balance_node i m l).short (node_inj i hm l)
    (n := n) (by simpa using hn)

lemma trace_bound (i : Bool) (hm : 2 ≤ m) {L : ℕ} (h : O L (disc i m l)) (n : ℕ) :
    O (L + (n+1-Fintype.card (Idx l))) (∑ u : Idx l, node i m u ^ n) := by
  simpa only [one_mul, card_univ] using (balance_node i m l).bound (node_inj i hm l)
    (node_deep i hm) h univ_nonempty n

end K20111.Average
