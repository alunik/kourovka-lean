import K1417.Statement
import K1417.Extension

/-! Short positive relations suffice for the whole group extension. -/
namespace K1417
open scoped commutatorElement

namespace Radius
variable {P G : Type} [Group P] [Group G]

def small (d : Letter → P) (r : ℕ) (x : P) : Prop :=
  ∃ w : List Letter, w.length ≤ r ∧ value d w = x

theorem cat (d : Letter → P) (u v : List Letter) :
    value d (u ++ v) = value d u * value d v := by simp [value]

lemma times {d : Letter → P} {m n : ℕ} {x y : P}
    (hx : small d m x) (hy : small d n y) : small d (m+n) (x*y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u ++ v, by rw [List.length_append]; omega, cat d u v⟩

lemma mono {d : Letter → P} {m n : ℕ} {x : P}
    (hx : small d m x) (h : m ≤ n) : small d n x := by
  obtain ⟨u, hu, e⟩ := hx
  exact ⟨u, hu.trans h, e⟩

lemma single (d : Letter → P) (l : Letter) : small d 1 (d l) :=
  ⟨[l], le_rfl, by simp [value]⟩

theorem onto (ψ : ℕ → G →* Multiplicative ℤ) (s : ℕ → G) (a : Letter → G)
    (fin : ∀ g, Set.Finite {i | ψ i g ≠ 1})
    (unit : ∀ i j, ψ i (s j) = if i = j then Multiplicative.ofAdd 1 else 1)
    (inv : ∀ l, small a 9 (a l)⁻¹)
    (pair : ∀ j, value a [(j, false),(j,true)] = s j)
    (short : ∀ g, (∀ i, ψ i g = 1) → small a 10 g) :
    Function.Surjective (value a) := by
  let U : Subgroup G :=
    { carrier := Set.range (value a)
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
        exact ⟨w ++ v, cat a w v⟩
      inv_mem' := by
        rintro _ ⟨w, rfl⟩
        induction w with
        | nil => exact ⟨[], by simp [value]⟩
        | cons l w ih =>
          obtain ⟨v, hv⟩ := ih
          obtain ⟨u, _, hu⟩ := inv l
          exact ⟨v ++ u, by rw [cat, hv, hu]; simp [value]⟩ }
  have htop : U = ⊤ := by
    apply spans ψ s fin unit U
    · intro x hx
      obtain ⟨u, _, e⟩ := short x hx
      exact ⟨u, e⟩
    · exact fun j => ⟨_, pair j⟩
  intro g
  change g ∈ U
  rw [htop]
  exact Subgroup.mem_top g

/-- In any group satisfying the prescribed short relations, words above the
common kernel can be shortened from length twenty to ten. -/
theorem inject (ψ : ℕ → G →* Multiplicative ℤ) (s c : ℕ → G)
    (unit : ∀ i j, ψ i (s j) = if i = j then Multiplicative.ofAdd 1 else 1)
    (hc : ∀ j i, ψ i (c j) = 1)
    (inv : ∀ l, small (letters s c) 9 (letters s c l)⁻¹)
    (pair : ∀ j, value (letters s c) [(j,false),(j,true)] = s j)
    (back : ∀ j, small (letters s c) 8 (s j)⁻¹)
    (short : ∀ g, (∀ i, ψ i g = 1) → small (letters s c) 10 g)
    (d : Letter → P) (p : P →* G)
    (surj : Function.Surjective (value d))
    (ev : ∀ l, p (d l) = letters s c l)
    (rel : ∀ w : List Letter, w.length ≤ 30 → value (letters s c) w = 1 → value d w = 1) :
    Function.Injective p := by
  have mapval (w : List Letter) : p (value d w) = value (letters s c) w := by
    induction w with
    | nil => simp [value]
    | cons l w ih =>
      change p (d l * value d w) = letters s c l * value (letters s c) w
      rw [map_mul, ev, ih]
  have trivial (x : P) (hx : small d 30 x) (hp : p x = 1) : x = 1 := by
    obtain ⟨w, hw, rfl⟩ := hx
    rw [mapval] at hp
    exact rel w hw hp
  have invert {x : P} {m n : ℕ} (hx : small d m x)
      (hy : small (letters s c) n (p x)⁻¹) (h : m+n ≤ 30) : small d n x⁻¹ := by
    obtain ⟨w, hw, e⟩ := hy
    refine ⟨w, hw, ?_⟩
    have t : x * value d w = 1 := trivial _ (mono (times hx ⟨w, hw, rfl⟩) h)
      (by rw [map_mul, mapval, e, mul_inv_cancel])
    exact inv_eq_of_mul_eq_one_right t |>.symm
  let zero (x : P) := ∀ i, ψ i (p x) = 1
  have flip {x : P} (h : zero x) : zero x⁻¹ := by
    intro i
    rw [map_inv, map_inv, h i, inv_one]
  have inv10 {x : P} (h : zero x) (hx : small d 20 x) : small d 10 x⁻¹ := by
    apply invert hx _ (le_refl 30)
    exact short _ (fun i => by rw [map_inv, h i, inv_one])
  have compress {x : P} (h : zero x) (hx : small d 20 x) : small d 10 x := by
    simpa only [inv_inv] using inv10 (flip h) (mono (inv10 h hx) (by decide))
  let N : Subgroup P :=
    { carrier := {x | zero x ∧ small d 10 x}
      one_mem' := ⟨fun i => by simp, [], by decide, rfl⟩
      mul_mem' := by
        rintro x y ⟨h, a⟩ ⟨k, b⟩
        have z : zero (x*y) := fun i => by rw [map_mul, map_mul, h i, k i, one_mul]
        exact ⟨z, compress z (times a b)⟩
      inv_mem' := by
        rintro x ⟨h, a⟩
        exact ⟨flip h, inv10 h (mono a (by decide))⟩ }
  have dinv (l : Letter) : small d 9 (d l)⁻¹ :=
    invert (single d l) (by rw [ev]; exact inv l) (by decide)
  have normLetter (l : Letter) (x : P) (hx : x ∈ N) : d l * x * (d l)⁻¹ ∈ N := by
    have z : zero (d l * x * (d l)⁻¹) := by
      intro i
      simp only [map_mul, map_inv, hx.1 i, mul_one, mul_inv_cancel]
    exact ⟨z, compress z (times (times (single d l) hx.2) (dinv l))⟩
  have : N.Normal := by
    constructor
    intro x hx g
    obtain ⟨w, rfl⟩ := surj g
    induction w with
    | nil => simpa [value]
    | cons l w ih =>
      change d l * value d w * x * (d l * value d w)⁻¹ ∈ N
      simpa only [mul_inv_rev, mul_assoc] using normLetter l _ ih
  let T := fun j : ℕ => d (j,false) * d (j,true)
  have pt (j : ℕ) : p (T j) = s j := by
    simpa [value, T] using (mapval [(j,false),(j,true)]).trans (pair j)
  have ts (j : ℕ) : small d 2 (T j) := times (single d _) (single d _)
  have ti (j : ℕ) : small d 8 (T j)⁻¹ :=
    invert (ts j) (by rw [pt]; exact back j) (by decide)
  refine kernel_step p ψ T N (fun x hx => trivial _ (mono hx.2 (by decide)))
    (fun _ hx => hx.1) (fun i j => by rw [pt, unit]) ?_ ?_
  · intro i j
    have z : zero ⁅T i, T j⁆ := by
      intro k
      rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _
    exact ⟨z, compress z (times (times (times (ts i) (ts j)) (ti i)) (ti j))⟩
  · let U := Subgroup.closure ((N : Set P) ∪ Set.range T)
    have mem (l : Letter) : d l ∈ U := by
      obtain ⟨j,b⟩ := l
      have ht : T j ∈ U := Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)
      have hz : zero (T j * T j * d (j,false)) := by
        intro i
        rw [map_mul p, map_mul p, pt, ev, letters, ← pow_two, ← mul_assoc,
          mul_inv_cancel, one_mul, hc]
      have hy : T j * T j * d (j,false) ∈ N :=
        ⟨hz, mono (times (times (ts j) (ts j)) (single d _)) (by decide)⟩
      have hu : T j * T j * d (j,false) ∈ U := Subgroup.subset_closure (Or.inl hy)
      have ha : d (j,false) ∈ U := by
        simpa only [inv_mul_cancel_left] using U.mul_mem (U.inv_mem (U.mul_mem ht ht)) hu
      cases b with
      | false => exact ha
      | true => simpa [T] using U.mul_mem (U.inv_mem ha) ht
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨w, rfl⟩ := surj x
    induction w with
    | nil => exact U.one_mem
    | cons l w ih => exact U.mul_mem (mem l) ih

end Radius
end K1417

