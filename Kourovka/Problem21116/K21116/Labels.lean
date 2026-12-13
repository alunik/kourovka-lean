import K21116.Basic

/-! Tree automorphisms that act diagonally below some level, with labels
depending on the vertex. Labels at a path are unique by tail separation. -/
namespace K21116
noncomputable section
open scoped Classical

variable {X : ℕ → Type} (ρ : Action X)

def AtVertex (p : Perm X) (n : ℕ) (x : Path X) (a : F) : Prop :=
  ∀ y : Path X, Same n x y → ∀ i : ℕ, n ≤ i → p y i = ρ i a (y i)

theorem shrink {x y : Path X} {n m : ℕ} (hn : n ≤ m) (h : Same m x y) :
    Same n x y := fun i hi => h i (lt_of_lt_of_le hi hn)

theorem mul_at {p r : Perm X} {m n : ℕ} {x : Path X} {a b : F} (hr : Preserves r)
    (hp : AtVertex ρ p m (r x) a) (hq : AtVertex ρ r n x b) :
    AtVertex ρ (p*r) (max m n) x (a*b) := by
  intro y he i hi
  obtain ⟨hi₁, hi₂⟩ := max_le_iff.mp hi
  change p (r y) i = _
  rw [hp (r y) ((hr m x y).2 (shrink (le_max_left _ _) he)) i hi₁,
    hq y (shrink (le_max_right _ _) he) i hi₂, map_mul]
  rfl

def treeGroup : Subgroup (Perm X) where
  carrier := {p | Preserves p ∧ Model ρ p}
  one_mem' := by
    refine ⟨fun n x y => Iff.rfl, 0, fun x => ⟨1, ?_⟩⟩
    intro y _ i _
    rw [map_one]
    rfl
  mul_mem' := by
    rintro p r ⟨hp, m, hp'⟩ ⟨hr, n, hr'⟩
    refine ⟨fun l x y => (hp l (r x) (r y)).trans (hr l x y), max m n, ?_⟩
    intro x
    obtain ⟨a, ha⟩ := hp' (r x)
    obtain ⟨b, hb⟩ := hr' x
    exact ⟨a*b, mul_at ρ hr ha hb⟩
  inv_mem' := by
    rintro p ⟨hp, n, h⟩
    have he : Preserves p⁻¹ := by
      intro l x y
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hp l (p⁻¹ x) (p⁻¹ y)).symm
    refine ⟨he, n, ?_⟩
    intro x
    obtain ⟨a, ha⟩ := h (p⁻¹ x)
    refine ⟨a⁻¹, ?_⟩
    intro y hy i hi
    have hh := ha (p⁻¹ y) ((he n x y).2 hy) i hi
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hh
    rw [map_inv, hh]
    exact ((ρ i a).symm_apply_apply _).symm

theorem group_spec (p : Perm X) : p ∈ treeGroup ρ ↔ Preserves p ∧ Model ρ p := Iff.rfl

def Separates : Prop := ∀ a b : F, ∀ n : ℕ, (∀ i, n ≤ i → ρ i a = ρ i b) → a = b

theorem unique_at (hs : Separates ρ) {p : Perm X} {m n : ℕ} {x : Path X} {a b : F}
    (ha : AtVertex ρ p m x a) (hb : AtVertex ρ p n x b) : a = b := by
  apply hs a b (max m n)
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := max_le_iff.mp hi
  apply Equiv.ext
  intro t
  let y := Function.update x i t
  have h : Same (max m n) x y := by
    intro j hj
    exact (Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hj hi)) t x).symm
  have e := (ha y (shrink (le_max_left _ _) h) i hi₁).symm.trans
    (hb y (shrink (le_max_right _ _) h) i hi₂)
  simpa [y] using e

theorem hasLabel (g : treeGroup ρ) (x : Path X) : ∃ a, ∃ n, AtVertex ρ g.val n x a := by
  obtain ⟨n,h⟩ := ((group_spec ρ _).mp g.property).2
  obtain ⟨a,ha⟩ := h x
  exact ⟨a,n,ha⟩

def label (g : treeGroup ρ) (x : Path X) : F := (hasLabel ρ g x).choose

theorem label_at (g : treeGroup ρ) (x : Path X) :
    ∃ n, AtVertex ρ g.val n x (label ρ g x) := (hasLabel ρ g x).choose_spec

theorem label_eq (hs : Separates ρ) (g : treeGroup ρ) (x : Path X) {a : F} {n : ℕ}
    (h : AtVertex ρ g.val n x a) : label ρ g x = a :=
  unique_at ρ hs (label_at ρ g x).choose_spec h

theorem label_mul (hs : Separates ρ) (g f : treeGroup ρ) (x : Path X) :
    label ρ (g*f) x = label ρ g (f.val x) * label ρ f x := by
  obtain ⟨m,hm⟩ := label_at ρ g (f.val x)
  obtain ⟨n,hn⟩ := label_at ρ f x
  exact label_eq ρ hs _ _ (mul_at ρ ((group_spec ρ _).mp f.property).1 hm hn)

theorem label_local (hs : Separates ρ) (g : treeGroup ρ) (q : F → ℝ) :
    Local (fun x => q (label ρ g x)) := by
  obtain ⟨n,h⟩ := ((group_spec ρ _).mp g.property).2
  refine ⟨n, ?_⟩
  intro x y he
  obtain ⟨a,ha⟩ := h x
  have hb : AtVertex ρ g.val n y a := by
    intro z hz
    exact ha z (fun i hi => (he i hi).trans (hz i hi))
  exact congrArg q ((label_eq ρ hs g x (n := n) ha).trans (label_eq ρ hs g y hb).symm)

def diagPerm (a : F) : Perm X := Equiv.piCongrRight (fun i => ρ i a)
def diag : F →* treeGroup ρ where
  toFun a := ⟨diagPerm ρ a, by
    rw [group_spec]
    refine ⟨?_, 0, fun x => ⟨a, fun y _ i _ => rfl⟩⟩
    intro n x y
    exact ⟨fun h i hi => (ρ i a).injective (h i hi), fun h i hi =>
      congrArg (ρ i a) (h i hi)⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    funext i
    change ρ i 1 (x i) = x i
    rw [map_one]
    rfl
  map_mul' a b := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    funext i
    change ρ i (a*b) (x i) = ρ i a (ρ i b (x i))
    rw [map_mul]
    rfl

theorem label_diag (hs : Separates ρ) (a : F) (x : Path X) :
    label ρ (diag ρ a) x = a :=
  label_eq ρ hs _ _ (n := 0) (fun _ _ _ _ => rfl)

end
end K21116
