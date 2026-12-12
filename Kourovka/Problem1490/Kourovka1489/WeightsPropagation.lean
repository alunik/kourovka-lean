import Kourovka1489.WeightsKernel

/-!
# Propagation of the two-step centralizer

Choose Y so that [X,Y,Y] vanishes. Two final singleton steps and incoming
fusion force Y to kill the last transition. The interior argument propagates
this fact back through the gap. The initial double supplies the boundary test.
-/

namespace Kourovka1489.Weights

open Kourovka1489.Actions

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {W : ℕ → Submodule F L} {X Y v w u : L} {p N i q : ℕ}

/-- The degree-three relation forces the final singleton transition
to kill Y. Otherwise the preceding singleton would be killed by X and Y. -/
theorem no_final_change {c r t : F} (hrel : ⁅⁅X,Y⁆,Y⁆ = 0)
    (hwx : ⁅w,X⁆ = c • u) (hwy : ⁅w,Y⁆ = u)
    (hvx : ⁅v,X⁆ = r • w) (hvy : ⁅v,Y⁆ = t • w) (hv : ⁅v,X⁆ ≠ 0 ∨ ⁅v,Y⁆ ≠ 0)
    (hb : ⁅u,Y⁆ ≠ 0) (hind : ∀ j : F, ⁅u,X⁆ ≠ j • ⁅u,Y⁆) : False := by
  have he : ⁅v,⁅X,Y⁆⁆ = (r-t*c) • u := by
    rw [right_commutator, hvx, hvy, smul_lie, smul_lie, hwy, hwx, smul_smul, sub_smul]
  have hh : ⁅v,⁅⁅X,Y⁆,Y⁆⁆ = 0 := by rw [hrel, lie_zero]
  rw [right_commutator, he, hvy, smul_lie, smul_lie, right_commutator, hwx, hwy,
    smul_lie, smul_sub, smul_smul] at hh
  have ht : t = 0 := by
    by_contra hne
    have hm : t • ⁅u,X⁆ = (t*c-(r-t*c)) • ⁅u,Y⁆ := by
      rw [sub_smul, sub_eq_zero.mp hh, sub_sub_cancel]
    apply hind (t⁻¹*(t*c-(r-t*c)))
    rw [mul_smul, ← hm, inv_smul_smul₀ hne]
  rw [ht, zero_mul, sub_zero, zero_smul, zero_smul, sub_zero, sub_zero] at hh
  have hr := (smul_eq_zero.mp hh).resolve_right hb
  rcases hv with h | h
  · exact h (by rw [hvx, hr, zero_smul])
  · exact h (by rw [hvy, ht, zero_smul])

/-- All intervening layers are lines, and bracket with X,Y generates
the next singleton from any nonzero element of the preceding singleton. -/
structure Thin (W : ℕ → Submodule F L) (X Y : L) (N i : ℕ) : Prop where
  line : ∀ q ≤ N, Module.finrank F (W (i+1+q)) ≤ 1
  nonzero : ∀ q ≤ N, ∃ z ∈ W (i+1+q), z ≠ 0
  active : ∀ q < N, ∀ z ∈ W (i+1+q), z ≠ 0 → ⁅z,X⁆ ≠ 0 ∨ ⁅z,Y⁆ ≠ 0

/-- No outgoing condition is needed at the last double. -/
structure Incoming (W : ℕ → Submodule F L) (X Y : L) (i : ℕ) : Prop where
  large : 2 ≤ Module.finrank F (W i)
  cover : ∀ z ∈ W (i-1), z ≠ 0 → ∀ w ∈ W i, ∃ r s : F, r • ⁅z,X⁆ + s • ⁅z,Y⁆ = w

variable [∀ j, Module.Finite F (W j)]

namespace Thin

theorem predecessor (h : Homogeneous W) (hx : X ∈ W 1) (hy : Y ∈ W 1)
    (hq : q < N) (hw : w ∈ W (i+1+q+1)) (hw₀ : w ≠ 0)
    (T : Thin W X Y N i) :
    ∃ v ∈ W (i+1+q), ∃ r t : F, ⁅v,X⁆ = r • w ∧ ⁅v,Y⁆ = t • w ∧
      (⁅v,X⁆ ≠ 0 ∨ ⁅v,Y⁆ ≠ 0) := by
  obtain ⟨v,hv,hv₀⟩ := T.nonzero q hq.le
  have hvx := h hv hx
  have hvy := h hv hy
  obtain ⟨r,hr⟩ := multiple (T.line (q+1) hq) hvx hw hw₀
  obtain ⟨t,ht⟩ := multiple (T.line (q+1) hq) hvy hw hw₀
  exact ⟨v,hv,r,t,hr,ht,T.active q hq v hv hv₀⟩

omit [∀ j, Module.Finite F (W j)] in
theorem incoming (h : Homogeneous W) (hx : X ∈ W 1) (hy : Y ∈ W 1)
    (d : Incoming W X Y (i+(N+2))) (hu : u ∈ W (i+1+N)) (hu₀ : u ≠ 0) :
    ⁅u,Y⁆ ≠ 0 ∧ ∀ c : F, ⁅u,X⁆ ≠ c • ⁅u,Y⁆ := by
  have hu' : u ∈ W (i+(N+2)-1) := by rw [show i+(N+2)-1=i+1+N by omega]; exact hu
  have ha := h hu hx
  have hb := h hu hy
  rw [show i+1+N+1=i+(N+2) by omega] at ha hb
  exact independent_of_cover d.large ha hb (d.cover u hu' hu₀)

theorem kill_final (T : Thin W X Y N i) (h : Homogeneous W)
    (hx : X ∈ W 1) (hy : Y ∈ W 1) (d : Incoming W X Y (i+(N+2)))
    (hrel : ⁅⁅X,Y⁆,Y⁆ = 0) (hn : 2 ≤ N)
    (hw : w ∈ W (i+1+(N-1))) : ⁅w,Y⁆ = 0 := by
  by_contra hz
  have hw₀ : w ≠ 0 := fun e => hz (by rw [e, zero_lie])
  have hw' : w ∈ W (i+1+(N-2)+1) := by rw [show i+1+(N-2)+1=i+1+(N-1) by omega]; exact hw
  obtain ⟨v,_,r,t,hr,ht,hv⟩ := T.predecessor h hx hy (by omega : N-2 < N) hw' hw₀
  have hu := h hw hy
  have hu' := h hw hx
  rw [show i+1+(N-1)+1=i+1+N by omega] at hu hu'
  obtain ⟨hb,hind⟩ := incoming h hx hy d hu hz
  obtain ⟨c,hc⟩ := multiple (T.line N le_rfl) hu' hu hz
  exact no_final_change hrel hc rfl hr ht hv hb hind

theorem kill_middle [CharP F p] (T : Thin W X Y N i)
    (h : Homogeneous W) (hx : X ∈ W 1) (hy : Y ∈ W 1)
    (d : Incoming W X Y (i+(N+2))) (hp : N+2 ≤ p)
    (hsmall : ∀ j, 2 ≤ j → j < N+2 → Module.finrank F (W j) ≤ 1)
    (hq : q+2 < N)
    (hk : ∀ k, q+1 < k → k < N → ∀ z ∈ W (i+1+k), ⁅z,Y⁆ = 0)
    (hw : w ∈ W (i+1+(q+1))) : ⁅w,Y⁆ = 0 := by
  by_contra hz
  let e := ⁅w,Y⁆
  let n := N-(q+2)
  let j := i+1+(q+2)
  have hw₀ : w ≠ 0 := fun h' => hz (by rw [h', zero_lie])
  obtain ⟨v,hm,r,t,hr,ht,hv⟩ := T.predecessor h hx hy (by omega : q < N) hw hw₀
  have he : e ∈ W j := h (n := 1) hw hy
  have hwx : ⁅w,X⁆ ∈ W j := h (n := 1) hw hx
  obtain ⟨c,hc⟩ := multiple (T.line (q+2) (by omega)) hwx he hz
  have hend : q+2+n = N := by unfold n; omega
  have mem (l : ℕ) : chain X e l ∈ W (i+1+(q+2+l)) := by
    rw [← Nat.add_assoc (i+1)]
    exact h.chain_mem hx he l
  have tail (l : ℕ) (hl : l < n) : ⁅chain X e l,Y⁆ = 0 :=
    hk (q+2+l) (by omega) (by omega) _ (mem l)
  have valid (l : ℕ) (hl : l ≤ n) : chain X e l ≠ 0 := by
    induction l with
    | zero => exact hz
    | succ l ih =>
      have hh := T.active (q+2+l) (by omega) _ (mem l) (ih (by omega))
      exact hh.resolve_right (not_not.mpr (tail l hl))
  have hu := mem n
  rw [hend] at hu
  obtain ⟨hb,hind⟩ := incoming h hx hy d hu (valid n le_rfl)
  have hkill : ⁅⁅v,chain X Y n⁆,Y⁆ = 0 := by
    have hmem := h hm (h.chain_mem hx hy n)
    rw [show i+1+q+(1+n) = i+1+(N-1) by omega] at hmem
    exact hk _ (by omega) (by omega) _ hmem
  exact no_interior_change h hx hy (by omega : n+2 < p) (hsmall _ (by omega) (by omega))
    (hsmall _ (by omega) (by omega)) hc rfl hr ht hv tail (valid n le_rfl) hb hind hkill

theorem kill_first (T : Thin W X Y N i)
    (h : Homogeneous W) (hx : X ∈ W 1) (hy : Y ∈ W 1) (d : Broad W X Y i)
    (hrel : ⁅⁅X,Y⁆,Y⁆ = 0) (hn : 2 ≤ N)
    (hk : ∀ z ∈ W (i+1+1), ⁅z,Y⁆ = 0)
    (hw : w ∈ W (i+1)) : ⁅w,Y⁆ = 0 := by
  have s : Singletons W X Y 0 i :=
    ⟨T.line 0 (by omega), fun _ h => by omega, fun _ h => by omega⟩
  obtain ⟨a,ha,haY⟩ := d.start s h hx
  let e := ⁅a,Y⁆
  have he := h ha hy
  obtain ⟨c,hc⟩ := multiple s.small (h ha hx) he haY
  obtain ⟨r,hr⟩ := multiple s.small hw he haY
  have hxy := hk _ (h he hx)
  have hyy := hk _ (h he hy)
  have hh : ⁅a,⁅⁅X,Y⁆,Y⁆⁆ = 0 := by rw [hrel, lie_zero]
  rw [right_commutator, right_commutator, right_commutator, hc, smul_lie, sub_lie,
    smul_lie, hyy, hxy, smul_zero, sub_zero, zero_sub, zero_sub, neg_neg] at hh
  have heY : ⁅e,Y⁆ = 0 := by
    by_contra hne
    exact (T.active 1 hn _ (h he hy) hne).elim (fun g => g hh) (fun g => g hyy)
  rw [hr, smul_lie]
  exact (congrArg (r • ·) heY).trans (smul_zero _)

/-- Every singleton transition in the gap has the same kernel. -/
theorem common_kernel [CharP F p] (T : Thin W X Y N i)
    (h : Homogeneous W) (hx : X ∈ W 1) (hy : Y ∈ W 1)
    (d : Broad W X Y i) (d' : Incoming W X Y (i+(N+2)))
    (hrel : ⁅⁅X,Y⁆,Y⁆ = 0) (hn : 2 ≤ N) (hp : N+2 ≤ p)
    (hsmall : ∀ j, 2 ≤ j → j < N+2 → Module.finrank F (W j) ≤ 1) :
    Singletons W X Y N i := by
  have tail (r : ℕ) : ∀ k, 0 < k → k < N → N-k ≤ r → ∀ z ∈ W (i+1+k), ⁅z,Y⁆ = 0 := by
    induction r with
    | zero => intro k hk hk' hle; omega
    | succ r ih =>
      intro k hk hk' hle z hz
      by_cases he : k = N-1
      · subst k
        exact T.kill_final h hx hy d' hrel hn hz
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact T.kill_middle h hx hy d' hp hsmall (by omega : l+2 < N)
        (fun j hj hj' => ih j (by omega) hj' (by omega)) hz
  have all (k : ℕ) (hk : k < N) (z : L) (hz : z ∈ W (i+1+k)) : ⁅z,Y⁆ = 0 := by
    cases k with
    | zero => exact T.kill_first h hx hy d hrel hn (tail N 1 (by omega) hn (by omega)) hz
    | succ k => exact tail N _ (by omega) hk (by omega) _ hz
  refine ⟨T.line 0 (by omega), all, ?_⟩
  intro k hk z hz hnz
  exact (T.active k hk z hz hnz).resolve_right (not_not.mpr (all k hk z hz))

end Thin

end Kourovka1489.Weights
