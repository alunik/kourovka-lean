import Kourovka1489.GradedGood
import Kourovka1489.GradedKernels
import Kourovka1489.GradedTriple

/-!
# Obtaining a surjective evaluation in the gap degree

Here i and j are zero-based indices of the endpoint factors. Their positive
degree difference is g+1. We first follow a nonzero vector through each of the
singleton factors, then test the terminal plane in three directions.
-/

namespace Kourovka1489.Graded

open Jacobi

variable {G : Type*} [Group G] {p i g j : ℕ} [Fact p.Prime]

namespace Triple

theorem chain_mem {v X : ModLie G p} (hv : v ∈ W G p (i+1)) (hX : X ∈ W G p 1) (n : ℕ) :
    chain X v n ∈ W G p (i+n+1) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact lie_W (i := i+n) (j := 0) ih hX

theorem chain_from_one {X Y : ModLie G p} (hX : X ∈ W G p 1) (hY : Y ∈ W G p 1) (n : ℕ) :
    chain X Y n ∈ W G p (n+1) := by
  simpa only [Nat.zero_add] using chain_mem (i := 0) hY hX n

/-- A regular direction is nonzero on every interior transition. -/
def Regular (G : Type*) [Group G] (p i j : ℕ) (X : ModLie G p) : Prop :=
  ∀ k, i < k → k+1 < j → ∃ z ∈ W G p (k+1), ⁅z,X⁆ ≠ 0

theorem regular_of_avoid [Finite G] (hG : IsPGroup p G)
    (hlines : ∀ k, i < k → k < j → width G p k = 1)
    {x : G} (hx : ∀ k, i < k → k+1 < j → x ∉ transitionKernel G k) :
    Regular G p i j (gen G p (first p x)) := by
  intro k hk hk'
  have hel := elementary_of_line Fact.out hG (hlines (k+1) (by omega) hk')
  have h := hx k hk hk'
  rw [transitionKernel_eq hel, Set.mem_preimage, SetLike.mem_coe, Jacobi.mem_gradeKernel] at h
  push Not at h
  exact h

theorem survive (hj : j = i+g+1) (hg : 0 < g)
    (hr : ∀ k, i < k → k < j → Module.finrank (ZMod p) (W G p (k+1)) = 1)
    {X a : ModLie G p} (hX : X ∈ W G p 1) (reg : Regular G p i j X)
    (ha : a ∈ W G p (i+2)) (ha0 : a ≠ 0) :
    chain X a (g-1) ∈ W G p j ∧ chain X a (g-1) ≠ 0 := by
  have hmem (n : ℕ) : chain X a n ∈ W G p (i+1+n+1) :=
    chain_mem (i := i+1) ha hX n
  have hnz (n : ℕ) (hn : n < g) : chain X a n ≠ 0 := by
    induction n with
    | zero => exact ha0
    | succ n ih =>
      have e := eq_span_singleton_of_mem_of_finrank_eq_one
        (hr (i+1+n) (by omega) (by omega)) (hmem n) (ih (by omega))
      obtain ⟨w,hw,hw'⟩ := reg (i+1+n) (by omega) (by omega)
      rw [e] at hw
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
      intro h0
      rw [chain] at h0
      exact hw' (by rw [smul_lie, h0, smul_zero])
  refine ⟨?_,hnz _ (by omega)⟩
  have h := hmem (g-1)
  rwa [show i+1+(g-1)+1 = j by omega] at h

theorem last_line (hj : j = i+g+1) (hg : 0 < g)
    (hr : ∀ k, i < k → k < j → Module.finrank (ZMod p) (W G p (k+1)) = 1) :
    Module.finrank (ZMod p) (W G p j) = 1 := by
  have h := hr (j-1) (by omega) (by omega)
  rwa [show j-1+1 = j by omega] at h

set_option maxHeartbeats 650000 in
theorem in_image (hj : j = i+g+1) (hg : 0 < g)
    (hr : ∀ k, i < k → k < j → Module.finrank (ZMod p) (W G p (k+1)) = 1)
    {X Y u b : ModLie G p} (hX : X ∈ W G p 1) (hY : Y ∈ W G p 1)
    (reg : Regular G p i j X) (hu : u ∈ W G p (i+1))
    (huX : ⁅u,X⁆ = 0) (huY : ⁅u,Y⁆ ≠ 0) (hb : b ∈ W G p j) :
    ⁅b,X⁆ ∈ (W G p (g+1)).map (bracketMap (ZMod p) u) := by
  have ha : ⁅u,Y⁆ ∈ W G p (i+2) := lie_W (i := i) (j := 0) hu hY
  obtain ⟨hm,hn⟩ := survive hj hg hr hX reg ha huY
  rw [eq_span_singleton_of_mem_of_finrank_eq_one (last_line hj hg hr) hm hn] at hb
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [smul_lie]
  apply Submodule.smul_mem
  refine ⟨chain X Y g, chain_from_one hX hY g, ?_⟩
  change ⁅u,chain X Y g⁆ = ⁅chain X ⁅u,Y⁆ (g-1),X⁆
  rw [on_kernel huX]
  change chain X ⁅u,Y⁆ g = chain X ⁅u,Y⁆ (g-1+1)
  rw [show g-1+1 = g by omega]

theorem change_terminal {b d X Y : ModLie G p}
    (hB : Module.finrank (ZMod p) (W G p j) = 1) (hb : b ∈ W G p j)
    (hd : d ∈ W G p j) (hd0 : d ≠ 0) (hX : ⁅b,X⁆ ≠ 0)
    (hY : ⁅b,Y⁆ ∉ Submodule.span (ZMod p) {⁅b,X⁆}) :
    ⁅d,X⁆ ≠ 0 ∧ ⁅d,Y⁆ ∉ Submodule.span (ZMod p) {⁅d,X⁆} := by
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hB hd hd0] at hb
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  constructor
  · intro h0
    exact hX (by rw [smul_lie,h0,smul_zero])
  · intro h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    apply hY
    apply Submodule.mem_span_singleton.mpr
    exact ⟨t,by rw [smul_lie,smul_lie,smul_comm t c,ht]⟩

theorem terminal_error (hj : j = i+g+1) (hg : 0 < g) (he : Even g)
    (hr : Module.finrank (ZMod p) (W G p j) = 1)
    {X Y v a : ModLie G p} (hX : X ∈ W G p 1) (hY : Y ∈ W G p 1)
    (hv : v ∈ W G p (i+1)) (hvx : ⁅v,X⁆ = -a)
    (hd : chain X a (g-1) ∈ W G p j) (hd0 : chain X a (g-1) ≠ 0) :
    ⁅v,chain X Y g⁆ + ⁅chain X a (g-1),Y⁆ ∈
      Submodule.span (ZMod p) {⁅chain X a (g-1),X⁆} := by
  have hc : chain X v g = -chain X a (g-1) := by
    calc
      _ = chain X v (g-1+1) := by rw [show g-1+1 = g by omega]
      _ = _ := by
        rw [chain_succ, hvx, ← neg_one_smul (ZMod p) a, chain_smul, neg_one_smul]
  have h := last_insertion (Submodule.span (ZMod p) {⁅chain X a (g-1),X⁆}) v X Y g (by
    intro k hk
    have hm := lie_W (chain_mem hv hX k) (chain_from_one hX hY (g-1-k))
    rw [show i+k+(g-1-k)+1+1 = j by omega,
      eq_span_singleton_of_mem_of_finrank_eq_one hr hd hd0] at hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    exact Submodule.mem_span_singleton.mpr ⟨c,by
      rw [← hc]
      exact (smul_lie c (chain X a (g-1)) X).symm⟩)
  erw [he.neg_one_pow, one_smul, hc, neg_lie, sub_neg_eq_add] at h
  exact h

theorem width_of_surj [Finite G] (hG : IsPGroup p G)
    (hV : Module.finrank (ZMod p) (W G p (j+1)) = 2) {u : ModLie G p}
    (h : W G p (j+1) ≤ (W G p (g+1)).map (bracketMap (ZMod p) u)) :
    2 ≤ width G p g := by
  let : Group.IsNilpotent G := hG.isNilpotent
  rw [← hV]
  exact (Submodule.finrank_mono h).trans
    ((Submodule.finrank_map_le _ _).trans (finrank_le_width hG g))

end Triple

open Triple

set_option maxHeartbeats 1000000 in
/-- Three directions give both a wide gap degree and a surjective evaluation,
using only the original prime field. -/
theorem triple_variation (G : Type*) [Group G] [Finite G]
    {p i g j : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (hp : Odd p)
    (hj : j = i+g+1) (hg : 0 < g) (he : Even g)
    (hV : Module.finrank (ZMod p) (W G p (j+1)) = 2)
    (hlines : ∀ k, i < k → k < j → width G p k = 1)
    (x y : G)
    (hx : ∃ v ∈ W G p (i+1), ⁅v,gen G p (first p x)⁆ ≠ 0)
    (hA : ∃ u ∈ W G p (i+1), ⁅u,gen G p (first p x)⁆ = 0 ∧ ⁅u,gen G p (first p y)⁆ ≠ 0)
    (hB : ∃ b ∈ W G p j, ⁅b,gen G p (first p x)⁆ ≠ 0 ∧
      ⁅b,gen G p (first p y)⁆ ∉ Submodule.span (ZMod p) {⁅b,gen G p (first p x)⁆})
    (hint : ∀ k, i < k → k+1 < j → x ∉ transitionKernel G k ∧
      y ∉ transitionKernel G k ∧ x*y ∉ transitionKernel G k) :
    2 ≤ width G p g ∧ (Good G p i g j x ∨ Good G p i g j y ∨ Good G p i g j (x*y)) := by
  let : Group.IsNilpotent G := hG.isNilpotent
  have h2 : (2:ZMod p) ≠ 0 := by
    have hlt : 2 < p := by
      have h := (Fact.out : p.Prime).two_le
      obtain ⟨k,hk⟩ := hp
      omega
    have h := mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
    simpa using h
  let X := gen G p (first p x)
  let Y := gen G p (first p y)
  have hX : X ∈ W G p 1 := (first p x).property
  have hY : Y ∈ W G p 1 := (first p y).property
  have hZ : X+Y ∈ W G p 1 := Submodule.add_mem _ hX hY
  have hpair : gen G p (first p (x*y)) = X+Y := by
    have hx' : x ∈ gamma G 0 := Subgroup.mem_top _
    have hy' : y ∈ gamma G 0 := Subgroup.mem_top _
    change reduce G p (symb ((gamma G 0).mul_mem hx' hy')) =
      reduce G p (symb hx') + reduce G p (symb hy')
    rw [symb_mul hx' hy', map_add]
  have hr (k : ℕ) (hk : i < k) (hk' : k < j) :
      Module.finrank (ZMod p) (W G p (k+1)) = 1 :=
    (finrank_eq_width hG (elementary_of_line Fact.out hG (hlines k hk hk'))).trans (hlines k hk hk')
  have rx : Regular G p i j X :=
    regular_of_avoid hG hlines (fun k hk hk' => (hint k hk hk').1)
  have ry : Regular G p i j Y :=
    regular_of_avoid hG hlines (fun k hk hk' => (hint k hk hk').2.1)
  have rz : Regular G p i j (X+Y) := by
    rw [← hpair]
    exact regular_of_avoid hG hlines (fun k hk hk' => (hint k hk hk').2.2)
  obtain ⟨u,hu,hux,huy⟩ := hA
  change ⁅u,X⁆ = 0 at hux
  change ⁅u,Y⁆ ≠ 0 at huy
  have hbr (v : ModLie G p) (hv : v ∈ W G p (i+1)) :
      ⁅v,X⁆ ∈ W G p (i+2) ∧ ⁅v,Y⁆ ∈ W G p (i+2) :=
    ⟨lie_W (i := i) (j := 0) hv hX, lie_W (i := i) (j := 0) hv hY⟩
  obtain ⟨v,hv,hvy,hvx⟩ := Triple.normalize (hr (i+1) (by omega) (by omega)) hu hux huy hx hbr
  have hz := Submodule.add_mem _ hu hv
  have hvx0 : ⁅v,X⁆ ≠ 0 := by rw [hvx]; exact neg_ne_zero.mpr huy
  have hzy : ⁅u+v,Y⁆ ≠ 0 := by rw [add_lie,hvy,add_zero]; exact huy
  have hzz : ⁅u+v,X+Y⁆ = 0 := by
    rw [add_lie,lie_add,lie_add,hux,hvy,hvx,zero_add,add_zero,add_neg_cancel]
  have hm (a : ModLie G p) (ha : a ∈ W G p (i+1)) :
      (W G p (g+1)).map (bracketMap (ZMod p) a) ≤ W G p (j+1) := by
    rintro _ ⟨w,hw,rfl⟩
    rw [hj]
    exact lie_W (i := i) (j := g) ha hw
  obtain ⟨b,hb,hbx,hby⟩ := hB
  obtain ⟨hd,hd0⟩ := survive hj hg hr hX rx (hbr u hu).2 huy
  have hrj := last_line hj hg hr
  obtain ⟨ha,hb'⟩ := change_terminal (X := X) (Y := Y) hrj hb hd hd0 hbx hby
  have hwe := terminal_error hj hg he hrj hX hY hv hvx hd hd0
  have huw : ⁅u,chain X Y g⁆ = ⁅chain X ⁅u,Y⁆ (g-1),X⁆ := by
    rw [on_kernel hux]
    change chain X ⁅u,Y⁆ g = chain X ⁅u,Y⁆ (g-1+1)
    rw [show g-1+1 = g by omega]
  have hy := in_image hj hg hr hY hX ry hv hvy hvx0 hd
  have hs := in_image hj hg hr hZ hY rz hz hzz hzy hd
  have eadd : ⁅chain X ⁅u,Y⁆ (g-1),X+Y⁆ =
      ⁅chain X ⁅u,Y⁆ (g-1),X⁆ + ⁅chain X ⁅u,Y⁆ (g-1),Y⁆ := LieRing.lie_add _ _ _
  erw [eadd] at hs
  rcases plane_test h2 hV (hm v hv) (hm _ hz) ha hb' (chain_from_one hX hY g)
      huw hwe hy hs with h | h
  · have hv0 : v ≠ 0 := fun e => hvx0 (by rw [e,zero_lie])
    exact ⟨width_of_surj hG hV h, Or.inr (Or.inl ⟨v,hv,hv0,hvy,fun _ ht => h ht⟩)⟩
  · have hz0 : u+v ≠ 0 := fun e => hzy (by rw [e,zero_lie])
    rw [← hpair] at hzz
    exact ⟨width_of_surj hG hV h, Or.inr (Or.inr ⟨u+v,hz,hz0,hzz,fun _ ht => h ht⟩)⟩

end Kourovka1489.Graded
