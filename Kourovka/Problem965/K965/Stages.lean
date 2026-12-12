import K965.Node
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Choose

/-! Finite initial trees with prescribed sections below them. -/
namespace K965

def layer (S : Set P) : ℕ → Set P
  | 0 => S
  | n+1 => grow (layer S n)

def eventual (S : Set P) : Set P := {x | ∃ n, x ∈ layer S n}

theorem increasing {S : Set P} (h : S ⊆ grow S) : Monotone (layer S) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact grow_mono ih

theorem seed_mem {S : Set P} {x : P} (hx : x ∈ S) : x ∈ eventual S := ⟨0,hx⟩

theorem grow_eventual {S : Set P} (h : S ⊆ grow S) : grow (eventual S) ⊆ eventual S := by
  rintro x ⟨s,f,hf,rfl⟩
  obtain ⟨a,ha⟩ := hf 0
  obtain ⟨b,hb⟩ := hf 1
  obtain ⟨c,hc⟩ := hf 2
  refine ⟨a+b+c+1,s,f,?_,rfl⟩
  intro i
  fin_cases i
  · exact increasing h (show a ≤ a+b+c by omega) ha
  · exact increasing h (show b ≤ a+b+c by omega) hb
  · exact increasing h (show c ≤ a+b+c by omega) hc

/-- A pair of possible sections can be replaced by one more initial level. -/
theorem layer_mul {S : Set P}
    (pair : ∀ {x y : P}, x ∈ S → y ∈ S → x * y ∈ grow S)
    (n : ℕ) {x y : P} (hx : x ∈ layer S n) (hy : y ∈ layer S n) :
    x * y ∈ layer S (n+1) := by
  induction n generalizing x y with
  | zero => exact pair hx hy
  | succ n ih =>
    obtain ⟨s,f,hf,rfl⟩ := hx
    obtain ⟨t,k,hk,rfl⟩ := hy
    exact ⟨s*t, _, fun i => ih (hf (t i)) (hk i), node_mul s t f k⟩

theorem layer_inv {S : Set P} (hi : ∀ x ∈ S, x⁻¹ ∈ S)
    (n : ℕ) {x : P} (hx : x ∈ layer S n) : x⁻¹ ∈ layer S n := by
  induction n generalizing x with
  | zero => exact hi x hx
  | succ n ih =>
    obtain ⟨s,f,hf,rfl⟩ := hx
    exact ⟨s⁻¹, _, fun i => ih (hf (s⁻¹ i)), node_inv s f⟩

def fromLabels (S : Set P) (e : 1 ∈ S)
    (hi : ∀ x ∈ S, x⁻¹ ∈ S)
    (pair : ∀ {x y : P}, x ∈ S → y ∈ S → x * y ∈ grow S) : Subgroup P where
  carrier := eventual S
  one_mem' := seed_mem e
  inv_mem' := by
    rintro x ⟨n,hx⟩
    exact ⟨n,layer_inv hi n hx⟩
  mul_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    have h : S ⊆ grow S := fun z hz => by simpa using pair hz e
    exact ⟨n+m+1,layer_mul pair (n+m)
      (increasing h (Nat.le_add_right n m) hx)
      (increasing h (Nat.le_add_left m n) hy)⟩

def stage (H : Subgroup P) : ℕ → Subgroup P
  | 0 => H
  | n+1 => up (stage H n)

theorem stage_set (H : Subgroup P) (n : ℕ) :
    (stage H n : Set P) = layer (H : Set P) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg grow ih

theorem stage_mono {H : Subgroup P} (h : H ≤ up H) : Monotone (stage H) := by
  intro i j hij
  change (stage H i : Set P) ⊆ (stage H j : Set P)
  rw [stage_set, stage_set]
  exact increasing h hij

def tower (H : Subgroup P) (h : H ≤ up H) : Subgroup P where
  carrier := {x | ∃ n, x ∈ stage H n}
  one_mem' := ⟨0,H.one_mem⟩
  mul_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    exact ⟨n+m,(stage H (n+m)).mul_mem (stage_mono h (Nat.le_add_right n m) hx)
      (stage_mono h (Nat.le_add_left m n) hy)⟩
  inv_mem' := by
    rintro x ⟨n,hx⟩
    exact ⟨n,(stage H n).inv_mem hx⟩

theorem up_mono {H K : Subgroup P} (h : H ≤ K) : up H ≤ up K := grow_mono h

theorem stage_le {H K : Subgroup P} (h : H ≤ K) (n : ℕ) : stage H n ≤ stage K n := by
  induction n with
  | zero => exact h
  | succ n ih => exact up_mono ih

theorem tower_le {H K : Subgroup P} {h : H ≤ up H} {k : K ≤ up K}
    (incl : H ≤ K) : tower H h ≤ tower K k := by
  rintro x ⟨n,hx⟩
  exact ⟨n,stage_le incl n hx⟩

theorem tower_eventual {H : Subgroup P} {h : H ≤ up H} {S : Set P}
    (inc : S ⊆ grow S) (base : (H : Set P) ⊆ eventual S) :
    (tower H h : Set P) ⊆ eventual S := by
  rintro x ⟨n,hx⟩
  induction n generalizing x with
  | zero => exact base hx
  | succ n ih =>
    have aux : (stage H n : Set P) ⊆ eventual S := fun _ hz => ih hz
    exact grow_eventual inc (grow_mono aux hx)

theorem split_layer {S : Set P} {A B : Subgroup P}
    (oneStep : ∀ z ∈ S, ∃ x ∈ A, ∃ y ∈ B, x*y = z)
    (n : ℕ) (z : P) (hz : z ∈ layer S n) :
    ∃ x ∈ stage A n, ∃ y ∈ stage B n, x*y = z := by
  induction n generalizing z with
  | zero => exact oneStep z hz
  | succ n ih =>
    obtain ⟨s,f,hf,rfl⟩ := hz
    choose x hx y hy hxy using fun i => ih (f i) (hf i)
    refine ⟨node s x, ⟨s,x,hx,rfl⟩, node 1 y, ⟨1,y,hy,rfl⟩, ?_⟩
    rw [node_mul, mul_one]
    exact congrArg (node s) (funext hxy)

theorem finite_up (H : Subgroup P) [Finite H] : Finite (up H) := by
  let F : Equiv.Perm I × (I → H) → up H := fun p =>
    ⟨node p.1 (fun i => p.2 i), ⟨p.1,_,fun i => (p.2 i).property,rfl⟩⟩
  apply Finite.of_surjective F
  rintro ⟨x,s,f,hf,rfl⟩
  exact ⟨(s,fun i => ⟨f i,hf i⟩),rfl⟩

theorem finite_stage (H : Subgroup P) [Finite H] (n : ℕ) : Finite (stage H n) := by
  induction n with
  | zero => exact ‹Finite H›
  | succ n ih => exact finite_up (stage H n)

theorem periodic_tower {H : Subgroup P} [Finite H] {h : H ≤ up H}
    {x : P} (hx : x ∈ tower H h) : IsOfFinOrder x := by
  obtain ⟨n,hn⟩ := hx
  let := finite_stage H n
  obtain ⟨m,hm,e⟩ := (isOfFinOrder_of_finite (⟨x,hn⟩ : stage H n)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg (stage H n).subtype e⟩

end K965
