import Kourovka1489.Graded
import Kourovka1489.Jacobi

/-!
# The Lie algebra of the lower central series modulo p

The first grade is numbered one in the Lie algebra, in accord with Jacobi.Generated.
The index of its corresponding group factor in Gr and width is zero.
-/

namespace Kourovka1489.Graded

open scoped commutatorElement DirectSum TensorProduct

variable {G : Type*} [Group G] {i j : ℕ} {x y : G}

/-- Every symbol of degree i+2 is a sum of brackets with the first component. -/
theorem next_induction {P : Raw G → Prop} (h0 : P 0)
    (ha : ∀ a b, P a → P b → P (a+b)) (hn : ∀ a, P a → P (-a))
    (hb : ∀ (a : G) (ha : a ∈ gamma G i) (b : G),
      P ⁅symb ha, symb (show b ∈ gamma G 0 from Subgroup.mem_top b)⁆)
    (hx : x ∈ gamma G (i+1)) : P (symb hx) := by
  let H : Subgroup G := {
    carrier := {g | ∃ hg : g ∈ gamma G (i+1), P (symb hg)}
    one_mem' := by
      refine ⟨(gamma G _).one_mem, ?_⟩
      rwa [(symb_eq_zero _).mpr (gamma G _).one_mem]
    mul_mem' := by
      rintro a b ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
      refine ⟨(gamma G _).mul_mem h₁ h₂, ?_⟩
      rw [symb_mul h₁ h₂]
      exact ha _ _ h₁' h₂'
    inv_mem' := by
      rintro a ⟨h,h'⟩
      refine ⟨(gamma G _).inv_mem h, ?_⟩
      rw [symb_inv h]
      exact hn _ h' }
  have hle : ⁅gamma G i, (⊤ : Subgroup G)⁆ ≤ H := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb'
    have h := hb a ha b
    rw [lie_symb ha (show b ∈ gamma G 0 from hb')] at h
    change ∃ hg : ⁅a,b⁆ ∈ gamma G (i+1), P (symb hg)
    have h₁ : ⁅a,b⁆ ∈ gamma G (i+1) := Subgroup.commutator_mem_commutator ha hb'
    have he := symb_congr (cmem (i := i) (j := 0) ha (show b ∈ gamma G 0 from hb')) h₁ rfl rfl
    exact ⟨h₁, he ▸ h⟩
  obtain ⟨_,he⟩ := hle hx
  exact he

/-- Every element of a group factor is killed by p. -/
def Elementary (G : Type*) [Group G] (p i : ℕ) : Prop :=
  ∀ a : Gr G i, p • a = 0

variable {p : ℕ}

theorem elementary_iff : Elementary G p i ↔
    ∀ (x : G) (hx : x ∈ gamma G i), p • symb hx = 0 := by
  constructor
  · intro h x hx
    rw [symb, ← map_nsmul, h, map_zero]
  · intro h a
    obtain ⟨x,hx,rfl⟩ := proj_surjective a
    apply DirectSum.of_injective (β := Gr G) i
    rw [map_nsmul, map_zero]
    exact h x hx

theorem Elementary.next (h : Elementary G p i) : Elementary G p (i+1) := by
  rw [elementary_iff] at h ⊢
  intro x hx
  apply next_induction (P := fun a => p • a = 0) _ _ _ _ hx
  · exact smul_zero _
  · intro a b ha hb
    rw [smul_add, ha, hb, zero_add]
  · intro a ha
    rw [smul_neg, ha, neg_zero]
  · intro a ha b
    rw [← nsmul_lie, h a ha, zero_lie]

theorem Elementary.mono (h : Elementary G p i) (hij : i ≤ j) : Elementary G p j := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih.next

theorem elementary_of_line [Finite G] (hp : p.Prime) (hG : IsPGroup p G)
    (hi : width G p i = 1) : Elementary G p i := by
  have hc : Nat.card (Gr G i) = p := by
    change Nat.card (layer G i) = p
    rw [layer_card G hp hG i, hi, pow_one]
  intro a
  simpa only [hc] using (card_nsmul_eq_zero' (x := a))

theorem gr_zero [Group.IsNilpotent G] (hi : Group.nilpotencyClass G ≤ i) (a : Gr G i) :
    a = 0 := by
  obtain ⟨x,hx,rfl⟩ := proj_surjective a
  apply DirectSum.of_injective (β := Gr G) i
  rw [map_zero]
  apply (symb_eq_zero hx).mpr
  have hbot : gamma G i = ⊥ := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hi
  rw [hbot, Subgroup.mem_bot] at hx
  rw [hx]
  exact (gamma G _).one_mem

instance finiteRaw [Finite G] [Group.IsNilpotent G] : Finite (Raw G) := by
  let f : Raw G → ((i : Fin (Group.nilpotencyClass G)) → Gr G i.val) := fun a i => a i.val
  apply Finite.of_injective f
  intro a b e
  apply DirectSum.ext
  intro i
  by_cases hi : i < Group.nilpotencyClass G
  · exact congrFun e ⟨i,hi⟩
  · rw [gr_zero (le_of_not_gt hi) (a i), gr_zero (le_of_not_gt hi) (b i)]

noncomputable section

/-- The graded Lie algebra modulo p. -/
abbrev ModLie (G : Type*) [Group G] (p : ℕ) := ZMod p ⊗[ℤ] Raw G

def reduce (G : Type*) [Group G] (p : ℕ) : Raw G →+ ModLie G p :=
  AddMonoidHom.mk' (fun a => (1 : ZMod p) ⊗ₜ[ℤ] a) (fun _ _ => TensorProduct.tmul_add _ _ _)

theorem reduce_lie (a b : Raw G) :
    ⁅reduce G p a, reduce G p b⁆ = reduce G p ⁅a,b⁆ := by
  change ⁅(1 : ZMod p) ⊗ₜ[ℤ] a, (1 : ZMod p) ⊗ₜ[ℤ] b⁆ = (1 : ZMod p) ⊗ₜ[ℤ] ⁅a,b⁆
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

def embed (G : Type*) [Group G] (p i : ℕ) : Gr G i →+ ModLie G p :=
  (reduce G p).comp (DirectSum.of (Gr G) i)

private theorem one_tmul_cancel {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod p) N] (f : M →ₗ[ℤ] N) {a b : M}
    (e : (1 : ZMod p) ⊗ₜ[ℤ] a = (1 : ZMod p) ⊗ₜ[ℤ] b) : f a = f b := by
  have h := congrArg (f.liftBaseChange (ZMod p)) e
  simpa only [LinearMap.liftBaseChange_one_tmul] using h

theorem embed_injective (h : Elementary G p i) : Function.Injective (embed G p i) := by
  let : Module (ZMod p) (Gr G i) := AddCommGroup.zmodModule h
  intro a b e
  have he : (1 : ZMod p) ⊗ₜ[ℤ] (DirectSum.of (Gr G) i a) =
      (1 : ZMod p) ⊗ₜ[ℤ] (DirectSum.of (Gr G) i b) := e
  have h₁ := one_tmul_cancel (DirectSum.component ℤ ℕ (Gr G) i) he
  change DirectSum.of (Gr G) i a i = DirectSum.of (Gr G) i b i at h₁
  rwa [DirectSum.of_eq_same, DirectSum.of_eq_same] at h₁

/-- The grade at positive degree i+1 is exactly the image of the group layer i. -/
def W (G : Type*) [Group G] (p : ℕ) : ℕ → Submodule (ZMod p) (ModLie G p)
  | 0 => ⊥
  | i+1 => AddSubgroup.toZModSubmodule p (embed G p i).range

theorem mem_W_iff (v : ModLie G p) :
    v ∈ W G p (i+1) ↔ ∃ x : G, ∃ hx : x ∈ gamma G i, reduce G p (symb hx) = v := by
  change (∃ a, embed G p i a = v) ↔ _
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨x,hx,rfl⟩ := proj_surjective a
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨proj hx,rfl⟩

theorem reduce_mem_W (p : ℕ) (hx : x ∈ gamma G i) : reduce G p (symb hx) ∈ W G p (i+1) :=
  (mem_W_iff _).mpr ⟨x,hx,rfl⟩

theorem lie_W {v w : ModLie G p} (hv : v ∈ W G p (i+1)) (hw : w ∈ W G p (j+1)) :
    ⁅v,w⁆ ∈ W G p (i+j+1+1) := by
  obtain ⟨x,hx,rfl⟩ := (mem_W_iff v).mp hv
  obtain ⟨y,hy,rfl⟩ := (mem_W_iff w).mp hw
  rw [reduce_lie, lie_symb hx hy]
  exact reduce_mem_W p _

theorem reduce_surjective (G : Type*) [Group G] (p : ℕ) : Function.Surjective (reduce G p) := by
  let S := AddSubgroup.toZModSubmodule p (reduce G p).range
  intro z
  change z ∈ S
  refine TensorProduct.inductionOn z ?_ ?_
  · intro c a
    have h : (1 : ZMod p) ⊗ₜ[ℤ] a ∈ S := ⟨a,rfl⟩
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using S.smul_mem c h
  · exact fun _ _ => S.add_mem

instance finiteModLie [Finite G] [Group.IsNilpotent G] : Finite (ModLie G p) :=
  Finite.of_surjective _ (reduce_surjective G p)

/-- Generators parametrized by the mod-p abelianization. -/
def gen (G : Type*) [Group G] (p : ℕ) := (W G p 1).subtype

def first (p : ℕ) (x : G) : W G p 1 :=
  ⟨_, reduce_mem_W p (show x ∈ gamma G 0 from Subgroup.mem_top x)⟩

theorem generated (G : Type*) [Group G] (p : ℕ) [Fact p.Prime] :
    Jacobi.Generated (gen G p) (W G p) := by
  refine ⟨fun e => e.property, ?_⟩
  rintro (_ | i) hi
  · omega
  let S := Submodule.span (ZMod p)
    {z | ∃ w ∈ W G p (i+1), ∃ e, ⁅w, gen G p e⁆ = z}
  apply le_antisymm
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := (mem_W_iff _).mp hv
    apply next_induction (P := fun a => reduce G p a ∈ S) _ _ _ _ hx
    · rw [map_zero]
      exact S.zero_mem
    · intro a b ha hb
      rw [map_add]
      exact S.add_mem ha hb
    · intro a ha
      rw [map_neg]
      exact S.neg_mem ha
    · intro a ha b
      rw [← reduce_lie]
      exact Submodule.subset_span ⟨_,reduce_mem_W p ha,first p b,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,e,rfl⟩
    exact lie_W (i := i) (j := 0) hw e.property

theorem card_W_le [Finite G] (hp : p.Prime) (hG : IsPGroup p G) (i : ℕ) :
    Nat.card (W G p (i+1)) ≤ p ^ width G p i := by
  rw [← layer_card G hp hG i]
  change Nat.card (Set.range (embed G p i)) ≤ Nat.card (Gr G i)
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization (embed G p i))
    Set.rangeFactorization_surjective

theorem card_W_eq [Finite G] (hp : p.Prime) (hG : IsPGroup p G) (h : Elementary G p i) :
    Nat.card (W G p (i+1)) = p ^ width G p i := by
  rw [← layer_card G hp hG i]
  change Nat.card (Set.range (embed G p i)) = Nat.card (Gr G i)
  exact Nat.card_range_of_injective (embed_injective h)

theorem pow_finrank_W [Finite G] [Fact p.Prime] (hG : IsPGroup p G) (i : ℕ) :
    p ^ Module.finrank (ZMod p) (W G p (i+1)) = Nat.card (W G p (i+1)) := by
  let : Group.IsNilpotent G := hG.isNilpotent
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := W G p (i+1)),
    Nat.card_eq_fintype_card, ZMod.card]

theorem finrank_le_width [Finite G] [Fact p.Prime] (hG : IsPGroup p G) (i : ℕ) :
    Module.finrank (ZMod p) (W G p (i+1)) ≤ width G p i := by
  have hp : p.Prime := Fact.out
  apply (pow_le_pow_iff_right₀ hp.one_lt).mp
  rw [pow_finrank_W hG]
  exact card_W_le hp hG i

theorem finrank_eq_width [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
    (h : Elementary G p i) : Module.finrank (ZMod p) (W G p (i+1)) = width G p i := by
  have hp : p.Prime := Fact.out
  apply (pow_right_strictMono₀ hp.one_lt).injective
  exact (pow_finrank_W hG i).trans (card_W_eq hp hG h)

end
end Kourovka1489.Graded
