import Kourovka1324.Filters

open Filter Topology Set
noncomputable section
namespace K1324
universe u

/-- Number of changes across adjacent letters in a binary word. -/
private def switches : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if a = b then 0 else 1) + switches (b :: l)

private theorem switches_not (l : List Bool) :
    switches (l.map Bool.not) = switches l := by
  induction l using switches.induct <;> simp_all [switches]

/-- Complementing the second word if necessary realizes either junction cost. -/
private theorem chooseJunction (l r : List Bool) (hl : l ≠ []) (hr : r ≠ [])
    (d : ℕ) (hd : d = 0 ∨ d = 1) :
    switches (l ++ r) = switches l + switches r + d ∨
    switches (l ++ r.map Bool.not) = switches l + switches r + d := by
  induction l using switches.induct with
  | case1 => exact (hl rfl).elim
  | case2 a =>
    cases r with
    | nil => exact (hr rfl).elim
    | cons b t =>
      have ht := switches_not (b :: t)
      cases a <;> cases b <;> rcases hd with hd | hd <;> subst d <;>
        simp [switches] at ht ⊢ <;> omega
  | case3 a b t ih =>
    specialize ih (by simp)
    simpa only [List.cons_append, switches, Nat.add_assoc, add_right_inj] using ih

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {N : ℕ}

private def recurrent (c : G → List Bool) (s : ZMod N) : Prop :=
  ∃ᶠ x in 𝓝 (1 : G), c x ≠ [] ∧ (switches (c x) : ZMod N) = s

variable [IsTopologicalGroup G]

private theorem recurrent_mul {c : G → List Bool}
    (hi : ∀ x, c x⁻¹ = (c x).map Bool.not)
    (hm : ∀ x, ∀ᶠ y in 𝓝 (1 : G), c (x * y) = c x ++ c y)
    {a b : ZMod N} (ha : recurrent c a) (hb : recurrent c b)
    (d : ℕ) (hd : d = 0 ∨ d = 1) : recurrent c (a + b + (d : ZMod N)) := by
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨x, ⟨hx, hxa⟩, hxu⟩ :=
    (ha.and_eventually (eventually_mem_set.mpr hU).eventually_nhds).exists
  have tx : Tendsto (fun y : G ↦ x * y) (𝓝 1) (𝓝 x) := by
    have ht : Continuous (fun y : G ↦ x * y) := by fun_prop
    simpa only [mul_one] using ht.tendsto 1
  have ti : Tendsto (Inv.inv : G → G) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using (continuous_inv (G := G)).tendsto 1
  have ey : ∀ᶠ y in 𝓝 (1 : G), x * y ∈ U ∧ c (x * y) = c x ++ c y :=
    (tx.eventually hxu).and (hm x)
  obtain ⟨y, ⟨hy, hyb⟩, ⟨hyu, hmy⟩, ⟨hiyu, hmiy⟩⟩ :=
    (hb.and_eventually (ey.and (ti.eventually ey))).exists
  rcases chooseJunction _ _ hx hy d hd with he | he
  · refine ⟨x * y, hyu, ?_, ?_⟩
    · rw [hmy]
      exact List.append_ne_nil_of_left_ne_nil hx _
    · rw [hmy, he, Nat.cast_add, Nat.cast_add, hxa, hyb]
  · refine ⟨x * y⁻¹, hiyu, ?_, ?_⟩
    · rw [hmiy]
      exact List.append_ne_nil_of_left_ne_nil hx _
    · rw [hmiy, hi, he, Nat.cast_add, Nat.cast_add, hxa, hyb]

private theorem recurrent_all [NeZero N] {c : G → List Bool}
    (hi : ∀ x, c x⁻¹ = (c x).map Bool.not)
    (hm : ∀ x, ∀ᶠ y in 𝓝 (1 : G), c (x * y) = c x ++ c y)
    {s : ZMod N} (hs : recurrent c s) (i : ZMod N) : recurrent c i := by
  have h : ∀ m j : ℕ, j < m → recurrent c ((m : ZMod N) * s + (j : ZMod N)) := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      by_cases hm0 : m = 0
      · subst m
        obtain rfl : j = 0 := by omega
        simpa using hs
      by_cases hj0 : j = 0
      · subst j
        have he := recurrent_mul hi hm (ih 0 (by omega)) hs 0 (Or.inl rfl)
        convert he using 1
        push_cast
        ring
      · have he := recurrent_mul hi hm (ih (j - 1) (by omega)) hs 1 (Or.inr rfl)
        convert he using 1
        rw [Nat.cast_sub (by omega : 1 ≤ j)]
        push_cast
        ring
  simpa only [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val] using
    h N i.val (ZMod.val_lt i)

/-- Finite convergence excludes nonempty binary codes arbitrarily near one. -/
theorem allSq_of_code (hf : Few G) (hc : HasCode G) : AllSq G := by
  obtain ⟨c, _, hc, hi, hm⟩ := hc
  by_contra h
  have hn : ∃ᶠ x in 𝓝 (1 : G), c x ≠ [] := by
    simpa only [Filter.Frequently, ne_eq, not_not, hc, AllSq] using h
  let k := Nat.card {p : Ultrafilter G // (p : Filter G) ≤ 𝓝 (1 : G)}
  let N := k + 1
  have : NeZero N := ⟨Nat.succ_ne_zero k⟩
  have hrec : ∃ᶠ x in 𝓝 (1 : G), ∃ s : ZMod N,
      c x ≠ [] ∧ (switches (c x) : ZMod N) = s :=
    hn.mono fun _ hx ↦ ⟨_, hx, rfl⟩
  obtain ⟨s, hs⟩ := frequently_exists.mp hrec
  have hk := few_colors hf (fun x ↦ (switches (c x) : ZMod N)) (fun i ↦
    (recurrent_all hi hm hs i).mono (fun _ hx ↦ hx.2))
  rw [Nat.card_eq_fintype_card, ZMod.card] at hk
  exact Nat.not_succ_le_self k hk

end K1324
