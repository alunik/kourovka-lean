import Kourovka1751.PeelRun

open Filter Topology Set
noncomputable section
namespace K1751.Peel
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

/-- Appending either a short word or its complement realizes both changes
at the junction. A common suffix pair works for every old witness. -/
private theorem interval (P : Pairing G) (c : G → List Bool)
    (hf : ∀ x, c x = [] → P.f x = x)
    (hi : ∀ x, c (P.f x) = (c x).map Bool.not)
    (he : ∀ x, ∀ U ∈ 𝓝 x, ∀ᶠ v in 𝓝 (1 : G), ∃ y ∈ U, c y = c x ++ c v)
    {U : Set G} (hu : IsOpen U) (hne : U.Nonempty) (k : ℕ) :
    ∃ b : ℕ, ∀ i : Fin (k+1), ∃ x ∈ U, c x ≠ [] ∧ switches (c x) = b + i.val := by
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    obtain ⟨v, hv, y, hy, heq⟩ :=
      (P.moves.and_eventually (he x U (hu.mem_nhds hx))).exists
    have hy' : c y ≠ [] := by
      rw [heq]
      exact fun h => hv (hf v (List.append_eq_nil_iff.mp h).2)
    refine ⟨switches (c y), fun i => ⟨y,hy,hy',?_⟩⟩
    have h0 : i.val = 0 := by omega
    rw [h0, Nat.add_zero]
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    choose x hx hw hs using hb
    have ha : ∀ᶠ v in 𝓝 (1 : G), ∀ i : Fin (k+1), ∃ y ∈ U, c y = c (x i) ++ c v :=
      eventually_all.mpr (fun i => he (x i) U (hu.mem_nhds (hx i)))
    have ht : Tendsto P.f (𝓝 1) (𝓝 1) := by
      simpa only [P.one] using P.cont.tendsto 1
    obtain ⟨v,hv,h₀,h₁⟩ := (P.moves.and_eventually (ha.and (ht.eventually ha))).exists
    have hv' : c v ≠ [] := fun h => hv (hf v h)
    refine ⟨b + switches (c v), ?_⟩
    intro i
    let j : Fin (k+1) := ⟨min i.val k, by omega⟩
    let d := i.val - j.val
    have hd : d = 0 ∨ d = 1 := by
      dsimp [d,j]
      omega
    have key : switches (c (x j)) + switches (c v) + d =
        b + switches (c v) + i.val := by
      rw [hs]
      dsimp [d,j]
      omega
    rcases chooseJunction _ _ (hw j) hv' d hd with h|h
    · obtain ⟨y,hy,heq⟩ := h₀ j
      refine ⟨y,hy,?_,?_⟩
      · rw [heq]
        exact List.append_ne_nil_of_left_ne_nil (hw j) _
      · rw [heq,h,key]
    · obtain ⟨y,hy,heq⟩ := h₁ j
      refine ⟨y,hy,?_,?_⟩
      · rw [heq]
        exact List.append_ne_nil_of_left_ne_nil (hw j) _
      · rw [heq,hi,h,key]

/-- Reducing change counts modulo k+1 contradicts any local bound of k. -/
theorem no_bound {P : Pairing G} (h : Splice P) {k : ℕ} (hb : Bound G k) : False := by
  obtain ⟨c,hf,hi,he⟩ := h
  obtain ⟨U,hu,hne,hfew⟩ := hb (fun x => (switches (c x) : ZMod (k+1)))
  obtain ⟨b,hb'⟩ := interval P c hf hi he hu hne k
  choose x hx _hw hs using hb'
  apply hfew x hx
  intro i j hij
  change (switches (c (x i)) : ZMod (k+1)) = (switches (c (x j)) : ZMod (k+1)) at hij
  rw [hs,hs,Nat.cast_add,Nat.cast_add,add_right_inj] at hij
  apply Fin.ext
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
    congrArg ZMod.val hij

end K1751.Peel
