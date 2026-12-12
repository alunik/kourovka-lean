import Kourovka1324.Filters

open Filter Topology Set
noncomputable section
namespace K1324
universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {I : Type v}

private def Rich (f : G → I →₀ ZMod 2) (U : Set G) (n : ℕ) : Prop :=
  ∀ A : Finset I, ∃ x ∈ U, 0 < n ∧ (f x).support.card = n ∧ Disjoint (f x).support A

/-- A positive support size can be realized away from any finite set of coordinates.
Otherwise the countably many finite obstructions separate a small neighborhood. -/
private theorem rich_exists (f : G → I →₀ ZMod 2) (hinj : Function.Injective f)
    (hmul : ∀ x y, f (x * y) = f x + f y) (hone : f 1 = 0)
    (hsq : ∀ x : G, x * x = 1)
    (hu : ∀ U ∈ 𝓝 (1 : G), ¬U.Countable) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ n, Rich f U n := by
  classical
  by_contra! h
  unfold Rich at h
  push Not at h
  choose A hA using h
  let D : Set I := ⋃ n : ℕ, (A n : Set I)
  have hD : D.Countable := Set.countable_iUnion (fun n => (A n).countable_toSet)
  have : Countable D := hD.to_subtype
  obtain ⟨V,hV,hVV⟩ := exists_nhds_one_split hU
  let r : V → D →₀ ZMod 2 := fun x => (f x.val).subtypeDomain (· ∈ D)
  suffices hr : Function.Injective r by
    exact hu V hV (Set.countable_coe_iff.mp hr.countable)
  intro x y he
  apply Subtype.ext
  by_contra hne
  let z := x.val * y.val
  have hz : z ∈ U := hVV _ x.property _ y.property
  have hn : 0 < (f z).support.card := by
    rw [Finset.card_pos, Finsupp.support_nonempty_iff]
    intro heq
    have he1 : x.val * y.val = 1 := hinj (heq.trans hone.symm)
    exact hne (mul_right_cancel (he1.trans (hsq y.val).symm))
  apply hA (f z).support.card z hz hn rfl
  refine Finset.disjoint_left.mpr ?_
  intro i hi hia
  have hiD : i ∈ D := Set.mem_iUnion.mpr ⟨_, hia⟩
  have hei : f x.val i = f y.val i := congrArg (fun g : D →₀ ZMod 2 => g ⟨i,hiD⟩) he
  have hzero : f y.val i + f y.val i = 0 := by
    have hh := (hmul y.val y.val).symm.trans (congrArg f (hsq y.val) |>.trans hone)
    exact congrArg (fun g : I →₀ ZMod 2 => g i) hh
  apply Finsupp.mem_support_iff.mp hi
  change f (x.val * y.val) i = 0
  rw [hmul, Finsupp.add_apply, hei, hzero]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem rich_double (f : G → I →₀ ZMod 2)
    (hmul : ∀ x y, f (x * y) = f x + f y) {U V : Set G} {n : ℕ}
    (h : Rich f V n) (hVV : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ U) :
    Rich f U (n * 2) := by
  classical
  intro A
  obtain ⟨x,hx,hn,hcx,hax⟩ := h A
  obtain ⟨y,hy,_,hcy,hay⟩ := h (A ∪ (f x).support)
  obtain ⟨hya,hyx⟩ := Finset.disjoint_union_right.mp hay
  refine ⟨x * y,hVV _ hx _ hy, by omega, ?_⟩
  rw [hmul, Finsupp.support_add_eq hyx.symm, Finset.card_union_of_disjoint hyx.symm,
    hcx,hcy, Finset.disjoint_union_left]
  exact ⟨by omega,hax,hya⟩

private theorem rich_steps (f : G → I →₀ ZMod 2)
    (hmul : ∀ x y, f (x * y) = f x + f y)
    (hr : ∀ U ∈ 𝓝 (1 : G), ∃ n, Rich f U n) :
    ∀ (k : ℕ) (U : Set G), U ∈ 𝓝 (1 : G) →
    ∃ b : ℕ, ∀ j ≤ k, ∃ n, Rich f U n ∧ Nat.log 2 n = b + j := by
  intro k
  induction k with
  | zero =>
    intro U hU
    obtain ⟨n,hn⟩ := hr U hU
    refine ⟨Nat.log 2 n, fun j hj => ⟨n,hn,?_⟩⟩
    omega
  | succ k ih =>
    intro U hU
    obtain ⟨V,hV,hVV⟩ := exists_nhds_one_split hU
    obtain ⟨b,hb⟩ := ih V hV
    refine ⟨b, ?_⟩
    intro j hj
    cases j with
    | zero =>
      obtain ⟨n,hn,hlog⟩ := hb 0 (Nat.zero_le _)
      refine ⟨n, ?_, hlog⟩
      intro A
      obtain ⟨x,hx,hrest⟩ := hn A
      exact ⟨x, by simpa using hVV x hx 1 (mem_of_mem_nhds hV), hrest⟩
    | succ j =>
      obtain ⟨n,hn,hlog⟩ := hb j (by omega)
      obtain ⟨_,_,hnp,_⟩ := hn ∅
      refine ⟨n*2,rich_double f hmul hn hVV, ?_⟩
      rw [Nat.log_mul_base (by decide : 1 < 2) hnp.ne', hlog, Nat.add_assoc]

theorem boolSmallNhd (hf : Few G) (f : G → I →₀ ZMod 2) (hinj : Function.Injective f)
    (hmul : ∀ x y, f (x * y) = f x + f y) (hone : f 1 = 0)
    (hsq : ∀ x : G, x * x = 1) : ∃ U ∈ 𝓝 (1 : G), U.Countable := by
  classical
  by_contra! hu
  have hr := rich_steps f hmul (fun _ hU => rich_exists f hinj hmul hone hsq hu hU)
  let N := Nat.card {p : Ultrafilter G // (p : Filter G) ≤ 𝓝 (1 : G)} + 1
  have : NeZero N := ⟨Nat.succ_ne_zero _⟩
  let c : G → ZMod N := fun x => ↑(Nat.log 2 (f x).support.card)
  have hc : ∀ i : ZMod N, ∃ᶠ x in 𝓝 (1 : G), c x = i := by
    intro i
    apply Filter.frequently_iff.mpr
    intro U hU
    obtain ⟨b,hb⟩ := hr N U hU
    obtain ⟨n,hn,hlog⟩ := hb (i - (b : ZMod N)).val (ZMod.val_lt _).le
    obtain ⟨x,hx,_,hcard,_⟩ := hn ∅
    refine ⟨x,hx,?_⟩
    change (↑(Nat.log 2 (f x).support.card) : ZMod N) = i
    rw [hcard,hlog,Nat.cast_add,ZMod.natCast_zmod_val,add_sub_cancel]
  have h := few_colors hf c hc
  rw [Nat.card_eq_fintype_card, ZMod.card] at h
  exact Nat.not_succ_le_self _ h

end K1324
