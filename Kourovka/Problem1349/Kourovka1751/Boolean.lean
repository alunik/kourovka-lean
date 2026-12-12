import Kourovka1751.Base

open Filter Topology Set
noncomputable section
namespace K1751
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

private theorem rich_progress (f : G → I →₀ ZMod 2)
    (hmul : ∀ x y, f (x * y) = f x + f y)
    (hr : ∀ U ∈ 𝓝 (1 : G), ∃ n, Rich f U n) (k : ℕ) :
    ∀ U ∈ 𝓝 (1 : G), ∃ n : ℕ, 0 < n ∧ ∀ j ≤ k, Rich f U (n * 2 ^ j) := by
  induction k with
  | zero =>
    intro U hU
    obtain ⟨n, h⟩ := hr U hU
    obtain ⟨_, _, hn, _⟩ := h ∅
    refine ⟨n, hn, fun j hj => ?_⟩
    simpa [Nat.eq_zero_of_le_zero hj] using h
  | succ k ih =>
    intro U hU
    obtain ⟨V,hV,hVV⟩ := exists_nhds_one_split hU
    obtain ⟨n, hn, h⟩ := ih V hV
    refine ⟨n, hn, ?_⟩
    rintro (_|j) hj
    · intro A
      obtain ⟨x,hx,hrest⟩ := h 0 (Nat.zero_le k) A
      exact ⟨x,by simpa using hVV x hx 1 (mem_of_mem_nhds hV),hrest⟩
    · rw [pow_succ, ← mul_assoc]
      exact rich_double f hmul (h j (Nat.le_of_succ_le_succ hj)) hVV

private theorem shifted_log {n j s : ℕ} (hn : 0 < n) (hs : s < 2 ^ j) :
    Nat.log 2 (n * 2 ^ j + s) = Nat.log 2 n + j := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hn.ne')).trans (Nat.le_add_right _ _)
  · rw [show Nat.log 2 n + j + 1 = (Nat.log 2 n).succ + j by omega, pow_add]
    have h := Nat.mul_le_mul_right (2 ^ j)
      (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left hs _) h

private theorem boolean_small {k : ℕ} (hb : Bound G k) (f : G → I →₀ ZMod 2)
    (hinj : Function.Injective f) (hmul : ∀ x y, f (x * y) = f x + f y)
    (hone : f 1 = 0) (hsq : ∀ x : G, x * x = 1) :
    ∃ U ∈ 𝓝 (1 : G), U.Countable := by
  classical
  by_contra! hu
  have hr := rich_progress f hmul (fun _ hU => rich_exists f hinj hmul hone hsq hu hU)
  let N := k + 1
  have : NeZero N := ⟨Nat.succ_ne_zero _⟩
  let c : G → ZMod N := fun x => ↑(Nat.log 2 (f x).support.card)
  obtain ⟨O, ho, ⟨x,hx⟩, hlim⟩ := hb c
  let s := (f x).support.card
  let V := {v : G | v * x ∈ O}
  have hv : V ∈ 𝓝 (1 : G) :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (show (1 : G) * x ∈ O by simpa using hx))
  obtain ⟨n, hn, h⟩ := hr (s + N) V hv
  have hall : ∀ i : ZMod N, ∃ y ∈ O, c y = i := by
    intro i
    let a := i - ((Nat.log 2 n : ℕ) : ZMod N) - (s : ZMod N)
    let j := s + a.val
    have hj : j ≤ s + N := Nat.add_le_add_left (ZMod.val_lt a).le _
    have hj' : s < 2 ^ j := lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_two_pow_self)
    obtain ⟨v,hv',_,he,hd⟩ := h j hj (f x).support
    refine ⟨v*x,hv',?_⟩
    change (↑(Nat.log 2 (f (v*x)).support.card) : ZMod N) = i
    rw [hmul, Finsupp.support_add_eq hd, Finset.card_union_of_disjoint hd,
      he, shifted_log hn hj', Nat.cast_add]
    dsimp only [j]
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
    dsimp only [a]
    abel
  choose y hy hcy using hall
  apply hlim (fun i => y (i.val : ZMod N)) (fun i => hy _)
  intro i j hij
  change c (y (i.val : ZMod N)) = c (y (j.val : ZMod N)) at hij
  rw [hcy, hcy] at hij
  exact Fin.ext (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (show i.val < N from i.isLt),
    Nat.mod_eq_of_lt (show j.val < N from j.isLt)] using congrArg ZMod.val hij)
open scoped IsMulCommutative
private theorem boolOpen (hs : AllSq G) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ x : H, x * x = 1 := by
  classical
  obtain ⟨V,hV,hVV⟩ := exists_nhds_one_split (s := {x : G | x*x = 1}) hs
  have hv : ∀ x ∈ V, x⁻¹ = x := by
    intro x hx
    apply inv_eq_of_mul_eq_one_right
    simpa using hVV x hx 1 (mem_of_mem_nhds hV)
  have hcomm : V.Pairwise Commute := by
    intro x hx y hy _
    have h := inv_eq_of_mul_eq_one_right (show x*y*(x*y) = 1 from hVV x hx y hy)
    rw [mul_inv_rev, hv _ hx, hv _ hy] at h
    exact h.symm
  let H := Subgroup.closure V
  have : IsMulCommutative H := Subgroup.isMulCommutative_closure hcomm
  refine ⟨H,H.isOpen_of_mem_nhds (Filter.mem_of_superset hV Subgroup.subset_closure), ?_⟩
  have hall : ∀ x ∈ H, x⁻¹ = x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hv x hx
    | one => exact inv_one
    | mul x y hx hy ihx ihy =>
      rw [mul_inv_rev, ihx, ihy]
      exact congrArg Subtype.val (mul_comm (⟨y,hy⟩ : H) (⟨x,hx⟩ : H))
    | inv x hx ih => exact congrArg Inv.inv ih
  intro x
  apply Subtype.ext
  exact inv_eq_iff_mul_eq_one.mp (hall x.val x.property)

/-- The subgroup generated by a countable subset of a Boolean group is
countable, as products of lists of generators suffice. -/
private theorem boolGenerated {H : Type u} [Group H] (hs : ∀ x : H, x * x = 1)
    {U : Set H} (hu : U.Countable) : (Subgroup.closure U : Set H).Countable := by
  have : Countable U := hu.to_subtype
  let p : List U → H := fun l => (l.map Subtype.val).prod
  apply (Set.countable_range p).mono
  intro x hx
  change x ∈ Subgroup.closure U at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact ⟨[⟨x,hx⟩],by simp [p]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨l,hl⟩ := ihx
    obtain ⟨k,hk⟩ := ihy
    exact ⟨l ++ k, by simp [p,← hl,← hk]⟩
  | inv x _ ih =>
    rw [inv_eq_of_mul_eq_one_right (hs x)]
    exact ih

private theorem boolGlobal {k : ℕ} (hf : Bound G k) (hs : ∀ x : G, x * x = 1) : Goal G := by
  classical
  let : CommGroup G := { ‹Group G› with
    mul_comm := fun x y => by
      have h := inv_eq_of_mul_eq_one_right (hs (x*y))
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (hs x),
        inv_eq_of_mul_eq_one_right (hs y)] at h
      exact h.symm }
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (by
    intro x
    rw [two_smul]
    exact hs x.toMul)
  let b := Module.Free.chooseBasis (ZMod 2) (Additive G)
  let f := fun x : G => b.repr (Additive.ofMul x)
  have hinj : Function.Injective f := by
    intro x y he
    exact Additive.ofMul.injective (b.repr.injective he)
  have hmul : ∀ x y, f (x * y) = f x + f y := fun x y =>
    map_add b.repr (Additive.ofMul x) (Additive.ofMul y)
  obtain ⟨U,hU,hu⟩ := boolean_small hf f hinj hmul (map_zero b.repr) hs
  refine ⟨Subgroup.closure U, ?_, boolGenerated hs hu, fun x _ => hs x⟩
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset hU Subgroup.subset_closure)

theorem sq_goal {k : ℕ} (hb : ∀ H : Subgroup G, Bound H k) (hs : AllSq G) :
    Goal G := by
  obtain ⟨H,ho,hsq⟩ := boolOpen hs
  obtain ⟨L,hL,hc,hsL⟩ := boolGlobal (hb H) hsq
  refine ⟨L.map H.subtype, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact ho.isOpenMap_subtype_val _ hL
  · rw [Subgroup.coe_map]
    exact hc.image _
  · rintro x ⟨y,hy,rfl⟩
    exact congrArg Subtype.val (hsL y hy)

theorem allSq_of_finiteIndex [T2Space G] (K : Subgroup G) [K.FiniteIndex]
    (hK : Goal K) : AllSq G := by
  have := Subgroup.finiteIndex_of_le K.le_topologicalClosure
  have ho := K.topologicalClosure.isOpen_of_isClosed_of_finiteIndex K.isClosed_topologicalClosure
  obtain ⟨L, hL, _, hs⟩ := hK
  obtain ⟨U, hu, hEq⟩ := isOpen_induced_iff.mp hL
  have h1 : (1 : G) ∈ U := by
    change (1 : K) ∈ Subtype.val ⁻¹' U
    rw [hEq]
    exact L.one_mem
  have hclosed : IsClosed {x : G | x * x = 1} := isClosed_eq (continuous_id.mul continuous_id) continuous_const
  have hU : U ∩ (K : Set G) ⊆ {x : G | x * x = 1} := by
    rintro x ⟨hx,hxK⟩
    have hxL : (⟨x,hxK⟩ : K) ∈ (L : Set K) := by rw [← hEq]; exact hx
    exact congrArg Subtype.val (hs _ hxL)
  rw [Subgroup.topologicalClosure_coe] at ho
  exact Filter.mem_of_superset ((hu.inter ho).mem_nhds ⟨h1,subset_closure K.one_mem⟩)
    (hu.inter_closure.trans (closure_minimal hU hclosed))

end K1751
