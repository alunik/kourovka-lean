import Kourovka1489.WeightsTable

/-!
# Recover the normalized windows from two-generator fusion

The hypotheses on each double are the incoming surjectivity and outgoing
nondegeneracy of the bracket in the chosen basis X,Y. The singletons use
the common kernel Y. No coefficient in either action row is prescribed.
-/

namespace Kourovka1489.Weights

open Kourovka1489.Actions

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {W : ℕ → Submodule F L} {X Y a b z : L} {i N q : ℕ}

/-- Initial singleton and the following N singleton transitions. -/
structure Singletons (W : ℕ → Submodule F L) (X Y : L) (N i : ℕ) : Prop where
  small : Module.finrank F (W (i+1)) ≤ 1
  kill : ∀ q < N, ∀ z ∈ W (i+1+q), ⁅z,Y⁆ = 0
  survives : ∀ q < N, ∀ z ∈ W (i+1+q), z ≠ 0 → ⁅z,X⁆ ≠ 0

/-- Two-generator fusion at a double and the singleton immediately after it. -/
structure Broad (W : ℕ → Submodule F L) (X Y : L) (i : ℕ) : Prop where
  large : 2 ≤ Module.finrank F (W i)
  cover : ∀ z ∈ W (i-1), z ≠ 0 → ∀ w ∈ W i, ∃ r s : F, r • ⁅z,X⁆ + s • ⁅z,Y⁆ = w
  detects : ∀ v ∈ W i, v ≠ 0 → ⁅v,X⁆ ≠ 0 ∨ ⁅v,Y⁆ ≠ 0

theorem multiple {V : Submodule F L} [Module.Finite F V]
    (h : Module.finrank F V ≤ 1) (ha : a ∈ V) (hb : b ∈ V) (hn : b ≠ 0) :
    ∃ c : F, a = c • b := by
  by_contra! hne
  let u : V := ⟨a,ha⟩
  let v : V := ⟨b,hb⟩
  have hi : LinearIndependent F ![u,v] := by
    apply linearIndependent_fin2.mpr
    change v ≠ 0 ∧ ∀ c : F, c • v ≠ u
    constructor
    · intro he
      exact hn (congrArg (fun w : V => (w:L)) he)
    · intro c he
      exact hne c (congrArg (fun w : V => (w:L)) he.symm)
  have h₂ : 2 ≤ Module.finrank F V := by simpa using hi.fintype_card_le_finrank
  omega

theorem independent_of_cover {V : Submodule F L}
    (h : 2 ≤ Module.finrank F V) (ha : a ∈ V) (hb : b ∈ V)
    (hc : ∀ w ∈ V, ∃ r s : F, r • a + s • b = w) :
    b ≠ 0 ∧ ∀ c : F, a ≠ c • b := by
  have low (v : L) (hv : v ∈ V) (hl : ∀ w ∈ V, ∃ c : F, c • v = w) : False := by
    have hle : Module.finrank F V ≤ 1 := by
      apply finrank_le_one (⟨v,hv⟩ : V)
      intro w
      obtain ⟨c,he⟩ := hl w w.property
      exact ⟨c, Subtype.ext he⟩
    omega
  constructor
  · intro he
    apply low a ha
    intro w hw
    obtain ⟨r,s,hr⟩ := hc w hw
    exact ⟨r, by simpa [he] using hr⟩
  · intro c he
    apply low b hb
    intro w hw
    obtain ⟨r,s,hr⟩ := hc w hw
    rw [he, smul_smul, ← add_smul] at hr
    exact ⟨_,hr⟩

theorem Broad.start [Module.Finite F (W (i+1))]
    (d : Broad W X Y i) (s : Singletons W X Y N i)
    (h : Homogeneous W) (hx : X ∈ W 1) : ∃ a ∈ W i, ⁅a,Y⁆ ≠ 0 := by
  by_contra! hkill
  let M : W i →ₗ[F] W (i+1) := {
    toFun z := ⟨⁅(z:L),X⁆, h z.property hx⟩
    map_add' u v := Subtype.ext (add_lie _ _ _)
    map_smul' c v := Subtype.ext (smul_lie _ _ _)
  }
  have hinj : Function.Injective M := by
    intro u v he
    have h₁ : ⁅(u:L),X⁆ = ⁅(v:L),X⁆ := congrArg (fun w : W (i+1) => (w:L)) he
    by_contra hn
    have hne : (u:L)-(v:L) ≠ 0 := sub_ne_zero.mpr (fun h => hn (Subtype.ext h))
    have hm := (W i).sub_mem u.property v.property
    rcases d.detects _ hm hne with h' | h'
    · exact h' (by rw [sub_lie, h₁, sub_self])
    · exact h' (hkill _ hm)
  have := (LinearMap.finrank_le_finrank_of_injective hinj).trans s.small
  exact (not_le_of_gt d.large) this

theorem Singletons.chain_ne (s : Singletons W X Y N i)
    (h : Homogeneous W) (hx : X ∈ W 1) (hz : z ∈ W (i+1)) (hn : z ≠ 0) (hq : q ≤ N) :
    chain X z q ≠ 0 := by
  induction q with
  | zero => exact hn
  | succ q ih => exact s.survives q hq _ (h.chain_mem hx hz q) (ih (by omega))

theorem Singletons.chain_kill (s : Singletons W X Y N i)
    (h : Homogeneous W) (hx : X ∈ W 1) (hz : z ∈ W (i+1)) (hq : q < N) :
    ⁅chain X z q,Y⁆ = 0 :=
  s.kill q hq _ (h.chain_mem hx hz q)

/-- Since the previous singleton is killed by Y, Jacobi kills bY. -/
theorem Singletons.last_YY (s : Singletons W X Y N i) (hn : 1 ≤ N)
    (h : Homogeneous W) (hx : X ∈ W 1) (hz : z ∈ W (i+1)) (hrel : ⁅⁅X,Y⁆,Y⁆ = 0) :
    ⁅⁅chain X z N,Y⁆,Y⁆ = 0 := by
  let v := chain X z (N-1)
  have hv : ⁅v,Y⁆ = 0 := s.chain_kill h hx hz (by omega)
  have he : ⁅v,X⁆ = chain X z N := by
    change chain X z (N-1+1) = chain X z N
    rw [Nat.sub_add_cancel hn]
  have hh : ⁅v,⁅⁅X,Y⁆,Y⁆⁆ = 0 := by rw [hrel, lie_zero]
  rw [right_commutator, right_commutator, hv, zero_lie, sub_zero, zero_lie,
    sub_zero, he] at hh
  exact hh

/-- The triangular pairing at the outgoing singleton has nonzero
off-diagonal entries. -/
theorem Broad.pairing [Module.Finite F (W (i+1))]
    (d : Broad W X Y i) (s : Singletons W X Y N i)
    (h : Homogeneous W) (hx : X ∈ W 1) (ha : a ∈ W i) (hb : b ∈ W i)
    (hbn : b ≠ 0) (hind : ∀ c : F, a ≠ c • b) (hby : ⁅b,Y⁆ = 0) :
    ⁅b,X⁆ ≠ 0 ∧ ⁅a,Y⁆ ≠ 0 := by
  have hbx := (d.detects b hb hbn).resolve_right (not_not.mpr hby)
  refine ⟨hbx,?_⟩
  intro hay
  obtain ⟨c,hc⟩ := multiple s.small (h ha hx) (h hb hx) hbx
  have hm := (W i).sub_mem ha ((W i).smul_mem c hb)
  rcases d.detects _ hm (sub_ne_zero.mpr (hind c)) with hx' | hy'
  · exact hx' (by rw [sub_lie, smul_lie, hc, sub_self])
  · exact hy' (by rw [sub_lie, smul_lie, hby, hay, smul_zero, sub_zero])

variable [∀ n, Module.Finite F (W n)]

/-- Normalize one window and retain the generator needed to start the next. -/
theorem normalize (s : Singletons W X Y N i)
    (t : Singletons W X Y N (i+(N+2))) (d : Broad W X Y (i+(N+2)))
    (hn : 1 ≤ N) (h : Homogeneous W) (hx : X ∈ W 1) (hy : Y ∈ W 1)
    (hrel : ⁅⁅X,Y⁆,Y⁆ = 0) (ha : a ∈ W i) (hay : ⁅a,Y⁆ ≠ 0) :
    ∃ A : Window F L N, A.X = X ∧ A.Y = Y ∧ A.a₀ = a ∧
      A.a ∈ W (i+(N+2)) ∧ ⁅A.a,Y⁆ ≠ 0 := by
  let e := ⁅a,Y⁆
  let u := chain X e N
  let a' := ⁅u,X⁆
  let b' := ⁅u,Y⁆
  let f := ⁅a',Y⁆
  have he : e ∈ W (i+1) := h ha hy
  have hu : u ∈ W (i+(N+2)-1) := by
    rw [show i+(N+2)-1 = i+1+N by omega]
    exact h.chain_mem hx he N
  have hu' : u ∈ W (i+1+N) := h.chain_mem hx he N
  have ha' : a' ∈ W (i+(N+2)) := by
    rw [show i+(N+2) = i+1+N+1 by omega]
    exact h hu' hx
  have hb' : b' ∈ W (i+(N+2)) := by
    rw [show i+(N+2) = i+1+N+1 by omega]
    exact h hu' hy
  have hu₀ : u ≠ 0 := s.chain_ne h hx he hay le_rfl
  have hby : ⁅b',Y⁆ = 0 := s.last_YY hn h hx he hrel
  obtain ⟨hb₀,hind⟩ := independent_of_cover d.large ha' hb' (d.cover u hu hu₀)
  obtain ⟨hbx,hf₀⟩ := d.pairing t h hx ha' hb' hb₀ hind hby
  have hf : f ∈ W (i+(N+2)+1) := h ha' hy
  obtain ⟨α,hα⟩ := multiple s.small (h ha hx) he hay
  obtain ⟨β,hβ⟩ := multiple t.small (h ha' hx) hf hf₀
  obtain ⟨c,hc⟩ := multiple t.small (h hb' hx) hf hf₀
  have hc₀ : c ≠ 0 := by
    intro hz
    exact hbx (by rw [hc, hz, zero_smul])
  exact ⟨{
    X := X
    Y := Y
    a₀ := a
    e := e
    f := f
    α := α
    β := β
    t := c
    t_ne := hc₀
    a₀X := hα
    a₀Y := rfl
    left := fun _ hq => s.chain_kill h hx he hq
    aX := hβ
    aY := rfl
    bX := hc
    bY := hby
    right := fun _ hq => t.chain_kill h hx hf hq
    last_ne := t.chain_ne h hx hf hf₀ le_rfl
  }, rfl, rfl, rfl, ha', hf₀⟩

theorem linked_of_incoming {A B : Window F L N}
    (hx : A.X = B.X) (hy : A.Y = B.Y) (ha : B.a₀ = A.a) : Linked A B := by
  refine ⟨hx, hy, ?_, ha.symm⟩
  have h : ⁅A.a,A.Y⁆ = A.f := A.aY
  rw [← h, hy, ← ha, B.a₀Y]

/-- Four consecutive strings give all three linked windows. -/
theorem linked_of_strings (hn : 1 ≤ N) (h : Homogeneous W)
    (hx : X ∈ W 1) (hy : Y ∈ W 1) (hrel : ⁅⁅X,Y⁆,Y⁆ = 0)
    (hs : ∀ k ≤ 3, Singletons W X Y N (i+k*(N+2)))
    (hd : ∀ k ≤ 3, Broad W X Y (i+k*(N+2))) :
    ∃ A B C : Window F L N, Linked A B ∧ Linked B C ∧ A.X = X ∧ A.Y = Y := by
  have hs₀ := hs 0 (by decide)
  have hd₀ := hd 0 (by decide)
  have hs₁ := hs 1 (by decide)
  have hd₁ := hd 1 (by decide)
  have hs₂ := hs 2 (by decide)
  have hd₂ := hd 2 (by decide)
  have hs₃ := hs 3 (by decide)
  have hd₃ := hd 3 (by decide)
  rw [zero_mul, add_zero] at hs₀ hd₀
  rw [one_mul] at hs₁ hd₁
  rw [show i+2*(N+2) = i+(N+2)+(N+2) by omega] at hs₂ hd₂
  rw [show i+3*(N+2) = i+(N+2)+(N+2)+(N+2) by omega] at hs₃ hd₃
  obtain ⟨a,ha,hay⟩ := hd₀.start hs₀ h hx
  obtain ⟨A,hax,hay,_,ha',ha'y⟩ := normalize hs₀ hs₁ hd₁ hn h hx hy hrel ha hay
  obtain ⟨B,hbx,hby,hb, hb',hb'y⟩ := normalize hs₁ hs₂ hd₂ hn h hx hy hrel ha' ha'y
  obtain ⟨C,hcx,hcy,hc,_,_⟩ := normalize hs₂ hs₃ hd₃ hn h hx hy hrel hb' hb'y
  exact ⟨A, B, C, linked_of_incoming (hax.trans hbx.symm) (hay.trans hby.symm) hb,
    linked_of_incoming (hbx.trans hcx.symm) (hby.trans hcy.symm) hc, hax, hay⟩

universe u

/-- Repeated gaps excluded from the two-generator fusion and common-kernel
conditions, with no assumed coefficients on either row. -/
theorem no_repeated_strings (G : Type u) [Group G] [Finite G]
    {p D a : ℕ} [CharP F p] {f : ℕ → ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hf : Profile G p f) (hend : f (Group.nilpotencyClass G) = a)
    (h : Homogeneous W) (hx : X ∈ W 1) (hy : Y ∈ W 1) (hrel : ⁅⁅X,Y⁆,Y⁆ = 0)
    (hs : ∀ k ≤ 3, Singletons W X Y (D-2) (i+k*D))
    (hd : ∀ k ≤ 3, Broad W X Y (i+k*D))
    (hdim : ∀ j, Module.finrank F (W (j+1)) ≤ width G p j)
    (hodd : D % 2 = 1) (hD : 5 ≤ D) (hle : 2*D ≤ p) (ha : (a+4)^2 < p)
    (hw₀ : width G p 0 = 2) (hi : ∀ j, 1 ≤ j → j < D-1 → width G p j = 1)
    (hwidth : ∀ j, 1 ≤ j → j < p → width G p j ≤ 2) : False := by
  obtain ⟨A,B,C,P,Q,hax,hay⟩ := linked_of_strings (i := i) (by omega : 1 ≤ D-2) h hx hy hrel
    (by simpa only [Nat.sub_add_cancel (by omega : 2 ≤ D)] using hs)
    (by simpa only [Nat.sub_add_cancel (by omega : 2 ≤ D)] using hd)
  exact no_repeated G hp hG hf hend P Q h (hax.symm ▸ hx) (hay.symm ▸ hy)
    hdim hodd hD hle ha hw₀ hi hwidth

end Kourovka1489.Weights
