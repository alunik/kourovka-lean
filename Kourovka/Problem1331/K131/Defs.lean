import Mathlib

open Equiv
noncomputable section
namespace K131
variable {X I : Type}

abbrev PG (X : Type) := Subgroup (Perm X)

def stab (G : PG X) (a : X) : PG X where
  carrier := {g | g ∈ G ∧ g a = a}
  one_mem' := ⟨G.one_mem, rfl⟩
  mul_mem' := by
    rintro g h ⟨hg, eg⟩ ⟨hh, eh⟩
    exact ⟨G.mul_mem hg hh, show g (h a) = a by rw [eh, eg]⟩
  inv_mem' := by
    rintro g ⟨hg, eg⟩
    exact ⟨G.inv_mem hg, g.symm_apply_eq.mpr eg.symm⟩

@[simp] theorem mem_stab {G : PG X} {g : Perm X} {a : X} :
    g ∈ stab G a ↔ g ∈ G ∧ g a = a := Iff.rfl

def Orb (G : PG X) (x : X) : Set X := {y | ∃ g ∈ G, g x = y}
def wt (G : PG X) (x : X) : ℕ := Nat.card (Orb G x)
def rk (G : PG X) : ℕ := Nat.card (Set.range (Orb G))
def Largest (G : PG X) (x : X) : Prop := ∀ y, wt G y ≤ wt G x

def Long (G : PG X) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ x, 1 < wt G x ∧ Largest G x ∧ Long (stab G x) n

def Trans (G : PG X) : Prop := ∀ x y : X, ∃ g ∈ G, g x = y
def Prim (G : PG X) : Prop := Trans G ∧
  ∀ r : X → X → Prop, Equivalence r →
    (∀ g ∈ G, ∀ x y, r x y → r (g x) (g y)) →
    (∃ x y, x ≠ y ∧ r x y) → ∀ x y, r x y

def Rich (G : PG X) (b : ℕ) : Prop :=
  ∃ t : Fin b → Fin 3 → X, ∀ i j, ∀ g ∈ G, (∀ u, g (t i u) = t j u) → i = j ∧ g = 1

def W (G : PG X) (I : Type) : PG (I → X) where
  carrier := {g | ∃ (σ : Perm I) (f : I → Perm X), (∀ i, f i ∈ G) ∧
      ∀ v i, g v i = f i (v (σ i))}
  one_mem' := ⟨1, fun _ => 1, fun _ => G.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨σ,f,hf,eg⟩ ⟨τ,k,hk,eh⟩
    exact ⟨τ * σ, fun i => f i * k (σ i), fun i => G.mul_mem (hf i) (hk _),
      fun v i => by change g (h v) i = _; rw [eg, eh]; rfl⟩
  inv_mem' := by
    rintro g ⟨σ,f,hf,eg⟩
    refine ⟨σ.symm, fun i => (f (σ.symm i))⁻¹, fun i => G.inv_mem (hf _), ?_⟩
    intro v i
    change g.symm v i = (f (σ.symm i)).symm _
    symm; apply (f (σ.symm i)).symm_apply_eq.mpr
    simpa using (eg (g.symm v) (σ.symm i))

theorem mem_W {G : PG X} {g : Perm (I → X)} : g ∈ W G I ↔
    ∃ (σ : Perm I) (f : I → Perm X), (∀ i, f i ∈ G) ∧
      ∀ v i, g v i = f i (v (σ i)) := Iff.rfl

def act (σ : Perm I) (f : I → Perm X) : Perm (I → X) where
  toFun v i := f i (v (σ i))
  invFun v i := (f (σ.symm i)).symm (v (σ.symm i))
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

theorem act_mem {G : PG X} (σ : Perm I) {f : I → Perm X} (hf : ∀ i, f i ∈ G) :
    act σ f ∈ W G I := ⟨σ, f, hf, fun _ _ => rfl⟩

theorem stab_W (G : PG X) (a : X) (I : Type) :
    stab (W G I) (fun _ => a) = W (stab G a) I := by
  ext g
  constructor
  · rintro ⟨⟨σ,f,hf,e⟩,hg⟩
    exact ⟨σ, f, fun i => ⟨hf i, (e (fun _ => a) i).symm.trans (congrFun hg i)⟩, e⟩
  · rintro ⟨σ,f,hf,e⟩
    exact ⟨⟨σ,f,fun i => (mem_stab.mp (hf i)).1,e⟩, funext fun i =>
      (e _ i).trans (mem_stab.mp (hf i)).2⟩
end K131
