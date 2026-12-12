import K2180.Limit

/-! Changing a word on an invariant family of open intervals. All statements
are about pointwise maps. No assumption about limit points of the family
is used. The integer potential may in particular be the bridge indicator. -/
namespace K2180.Correction
open Set
noncomputable section
variable {I X : Type} [LinearOrder X]

structure Family (I X : Type) [LinearOrder X] where
  chart : I → X → ℝ
  inj : ∀ i, Function.Injective (chart i)
  disj : Pairwise (fun i j => Disjoint (range (chart i)) (range (chart j)))
  open_box : ∀ i, IsOpen (range (chart i))

namespace Family
variable (F : Family I X)
def active := ⋃ i, range (F.chart i)

theorem mem (i : I) (x : X) : F.chart i x ∈ F.active :=
  mem_iUnion.mpr ⟨i, x, rfl⟩

theorem open_active : IsOpen F.active := isOpen_iUnion F.open_box

theorem unique {i j : I} {x y : X} (e : F.chart i x = F.chart j y) : i = j ∧ x = y := by
  have hi : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (F.disj ne) ⟨x, rfl⟩ ⟨y, e.symm⟩
  subst j
  exact ⟨rfl, F.inj i e⟩

/-- A permutation on the family need not be the identity on its complement. -/
def Follows (g : Line) (σ : Equiv.Perm I) (u : I → X ≃o X) : Prop :=
  ∀ i x, g (F.chart i x) = F.chart (σ i) (u i x)

theorem image_iff {g : Line} {σ : Equiv.Perm I} {u : I → X ≃o X}
    (h : F.Follows g σ u) (y : ℝ) : g y ∈ F.active ↔ y ∈ F.active := by
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨x, hx⟩ := hi
    obtain ⟨j, rfl⟩ := σ.surjective i
    obtain ⟨z, rfl⟩ := (u j).surjective x
    rw [← h j z] at hx
    rw [← g.injective hx]
    exact F.mem _ _
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨x, rfl⟩ := hi
    rw [h]
    exact F.mem _ _

/-- Equality on ranges plus equality off the union is extensional equality. -/
theorem ext {f g : Line}
    (inside : ∀ i x, f (F.chart i x) = g (F.chart i x))
    (outside : ∀ y, y ∉ F.active → f y = g y) : f = g := by
  ext y
  by_cases hy : y ∈ F.active
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨x, rfl⟩ := hi
    exact inside i x
  exact outside _ hy

/-- The initial correction and every subsequent update use the same
calculation. On the complement one only needs equality of the old
composites there, which is inherited through a lift of the whole maps. -/
theorem conjugate {h h₀ k : Line} (σ : Equiv.Perm I)
    (p : I → X ≃o X) (q : I → X ≃o X)
    (base : F.Follows h₀ σ (fun _ => 1))
    (word : F.Follows h σ q)
    (corr : F.Follows k 1 p)
    (edge : ∀ i, q i * p i = p (σ i))
    (off : ∀ y, y ∉ F.active → h (k y) = k (h₀ y)) :
    h = k * h₀ * k⁻¹ := by
  have eq : h * k = k * h₀ := by
    apply F.ext
    · intro i x
      change h (k (F.chart i x)) = k (h₀ (F.chart i x))
      rw [corr, base]
      change h (F.chart i (p i x)) = k (F.chart (σ i) x)
      rw [word, corr]
      change F.chart (σ i) ((q i * p i) x) = F.chart (σ i) (p (σ i) x)
      rw [edge]
    · exact off
  rw [← eq, mul_inv_cancel_right]

theorem update {h h' h₀ k k' : Line} (σ : Equiv.Perm I)
    (p p' q' : I → X ≃o X)
    (base : F.Follows h₀ σ (fun _ => 1))
    (prev : h = k * h₀ * k⁻¹)
    (corr : F.Follows k 1 p)
    (word' : F.Follows h' σ q')
    (corr' : F.Follows k' 1 p')
    (edge : ∀ i, q' i * p' i = p' (σ i))
    (same_h : ∀ y, y ∉ F.active → h' y = h y)
    (same_k : ∀ y, y ∉ F.active → k' y = k y) :
    h' = k' * h₀ * k'⁻¹ := by
  apply F.conjugate σ p' q' base word' corr' edge
  intro y hy
  rw [same_k _ hy, same_h _ (mt (F.image_iff corr y).mp hy),
    same_k _ (mt (F.image_iff base y).mp hy)]
  have eq : h * k = k * h₀ := by rw [prev, inv_mul_cancel_right]
  exact DFunLike.congr_fun eq y

theorem potential {G : Type*} [Group G] (a : G) (m n : ℤ) :
    a ^ (n - m) * a ^ m = a ^ n := by rw [← zpow_add, sub_add_cancel]

theorem assemble {h k c h₀ r : Line} (eq : h = k * h₀ * k⁻¹)
    (background : h₀ = c * r * c⁻¹) : h = k * c * r * (k * c)⁻¹ := by
  rw [eq, background]
  group

end Family

section Traces
variable {α : Type} (s t : α → Line)
def run (s : α → Line) (w : List α) : Line := (w.map s).prod

/-- Exactly the points where a letter can read a designated box. -/
def reads (D : α → Set ℝ) : List α → Set ℝ
  | [] => ∅
  | a :: v => reads D v ∪ (run s v) ⁻¹' D a

theorem first_visit (D : α → Set ℝ) (same : ∀ a y, y ∉ D a → t a y = s a y)
    (w : List α) (y : ℝ) (hy : y ∉ reads s D w) :
    run t w y = run s w y := by
  induction w with
  | nil => rfl
  | cons a v ih =>
    rw [reads, mem_union, not_or] at hy
    change t a (run t v y) = s a (run s v y)
    rw [ih hy.1]
    exact same _ _ hy.2

theorem reads_preimage (π : ℝ → ℝ) (sc : ∀ a x, π (t a x) = s a (π x))
    (D : α → Set ℝ) (w : List α) :
    reads t (fun a => π ⁻¹' D a) w = π ⁻¹' reads s D w := by
  have lift_run (v : List α) (x : ℝ) : π (run t v x) = run s v (π x) := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      change π (t a (run t v x)) = s a (run s v (π x))
      rw [sc, ih]
  induction w with
  | nil => rfl
  | cons a v ih =>
    ext x
    simp only [reads, ih, mem_union, mem_preimage, lift_run]

end Traces
end
end K2180.Correction
