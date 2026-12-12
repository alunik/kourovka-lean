import Mathlib

/-!
# Neumann's problem 8.50

Right translation on functions is a left group action. The ordered product
read up to the current position converts a difference of two translations
into right multiplication by a prescribed endomorphism.
-/

noncomputable section
namespace Neumann

abbrev W := ℕ → ℤ
abbrev R := Module.End ℤ W

/-- Read every other entry, beginning with entry i. -/
def read (i : ℕ) : R where
  toFun w n := w (2 * n + i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Insert values in the slots of parity i. -/
def insertAt (i : ℕ) : R where
  toFun w n := if n % 2 = i then w (n / 2) else 0
  map_add' u v := by
    funext n
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' a v := by
    funext n
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem cancel (i j : ℕ) (hi : i < 2) :
    read i * insertAt j = if i = j then 1 else 0 := by
  ext w n
  have h : (2 * n + i) % 2 = i := by omega
  have e : (2 * n + i) / 2 = n := by omega
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    change (if (2 * n + i) % 2 = i then w ((2 * n + i) / 2) else 0) = w n
    rw [h, e, ite_eq_left rfl]
  · rw [ite_eq_right hij]
    change (if (2 * n + i) % 2 = j then w ((2 * n + i) / 2) else 0) = 0
    rw [h, ite_eq_right hij]

theorem partition : insertAt 0 * read 0 + insertAt 1 * read 1 = 1 := by
  ext w n
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
  · have e : 2 * (n / 2) = n := by omega
    simp [insertAt, read, h, e]
  · have e : 2 * (n / 2) + 1 = n := by omega
    simp [insertAt, read, h, e]

/-- The shift acts on configurations of the additive group of R. -/
@[ext] structure Shift where
  cfg : ℤ → R
  pos : ℤ

namespace Shift

instance : Group Shift where
  mul x y := ⟨fun i => x.cfg i + y.cfg (i - x.pos), x.pos + y.pos⟩
  one := ⟨fun _ => 0, 0⟩
  inv x := ⟨fun i => -x.cfg (i + x.pos), -x.pos⟩
  mul_assoc x y z := by
    apply Shift.ext
    · funext i
      change (x.cfg i + y.cfg (i - x.pos)) + z.cfg (i - (x.pos + y.pos)) =
        x.cfg i + (y.cfg (i - x.pos) + z.cfg (i - x.pos - y.pos))
      rw [add_assoc, sub_add_eq_sub_sub]
    · exact add_assoc _ _ _
  one_mul x := by
    apply Shift.ext
    · funext i
      change (0 : R) + x.cfg (i - 0) = x.cfg i
      simp
    · exact zero_add _
  mul_one x := by
    apply Shift.ext
    · funext i
      exact add_zero _
    · exact add_zero _
  inv_mul_cancel x := by
    apply Shift.ext
    · funext i
      change -x.cfg (i + x.pos) + x.cfg (i - -x.pos) = 0
      simp
    · exact neg_add_cancel _

def t : Shift := ⟨fun _ => 0, 1⟩
def lamp (s : R) : Shift := ⟨fun i => if i = 0 then s else 0, 0⟩

def labels : Set R := {read 0, read 1, insertAt 0, insertAt 1}
def gens : Set Shift := Insert.insert t (lamp '' labels)
def group : Subgroup Shift := Subgroup.closure gens
abbrev G := ↥group

/-- The recursion fixes the order of the factors even for noncommuting labels. -/
def scan (f : ℤ → R) : ℕ → R
  | 0 => 1
  | n + 1 => scan f n * f n

theorem scan_congr (f g : ℤ → R) (n : ℕ) (h : ∀ j : ℕ, j < n → f j = g j) :
    scan f n = scan g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, scan, ih (fun j hj => h j (by omega)), h n (by omega)]

def value (x : Shift) : R :=
  if 0 ≤ x.pos then scan x.cfg x.pos.toNat else 0

theorem difference (x : Shift) (s : R) :
    value (x * (lamp s * t)) - value (x * t) = value x * s := by
  let f : ℤ → R := fun i => x.cfg i + if i - x.pos = 0 then s else 0
  have eq1 : x * (lamp s * t) = ⟨f, x.pos + 1⟩ := by
    apply Shift.ext
    · funext i
      change x.cfg i + ((if i - x.pos = 0 then s else 0) + 0) = f i
      simp [f]
    · change x.pos + (0 + 1) = _
      simp
  have eq2 : x * t = ⟨x.cfg, x.pos + 1⟩ := by
    apply Shift.ext
    · funext i
      exact add_zero _
    · rfl
  rw [eq1, eq2]
  by_cases hx : 0 ≤ x.pos
  · have h : scan f x.pos.toNat = scan x.cfg x.pos.toNat := by
      apply scan_congr
      intro j hj
      simp [f, show (j : ℤ) - x.pos ≠ 0 by omega]
    have hn : (x.pos + 1).toNat = x.pos.toNat + 1 := by omega
    have he : f x.pos.toNat = x.cfg x.pos.toNat + s := by
      simp [f, Int.toNat_of_nonneg hx]
    simp only [value, ite_eq_left hx, ite_eq_left (show 0 ≤ x.pos + 1 by omega),
      hn, scan, h, he, mul_add, add_sub_cancel_left]
  · have hn : (x.pos + 1).toNat = 0 := by omega
    simp [value, hx, hn, scan]

theorem fg : Group.FG G := by
  apply (Group.fg_iff_subgroup_fg group).2
  apply (Subgroup.fg_iff group).2
  refine ⟨gens, rfl, Set.Finite.insert _ (Set.Finite.image _ ?_)⟩
  unfold labels
  exact (Set.finite_singleton _).insert _ |>.insert _ |>.insert _

def kernel : Subgroup G where
  carrier := {x | x.val.pos = 0}
  mul_mem' {x y} hx hy := by
    change x.val.pos + y.val.pos = 0
    exact (congrArg₂ (· + ·) hx hy).trans (zero_add _)
  one_mem' := rfl
  inv_mem' {x} hx := by
    change -x.val.pos = 0
    exact (congrArg Neg.neg hx).trans neg_zero

theorem metabelian : Subgroup.derivedSeries G 2 = ⊥ := by
  have h : Subgroup.derivedSeries G 1 ≤ kernel := by
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
    intro a _ b _
    change a.val.pos + b.val.pos + -a.val.pos + -b.val.pos = 0
    omega
  rw [Subgroup.derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  have h₁ : a.val.pos = 0 := h ha
  have h₂ : b.val.pos = 0 := h hb
  apply Subtype.ext
  apply Shift.ext
  · funext i
    change a.val.cfg i + b.val.cfg (i - a.val.pos) =
      b.val.cfg i + a.val.cfg (i - b.val.pos)
    rw [h₁, h₂, sub_zero, add_comm]
  · exact add_comm _ _

abbrev A := MonoidAlgebra ℤ G
abbrev Space := G → R

/-- Right translation, with the group acting on the left. -/
def translate : G →* Module.End ℤ Space where
  toFun g :=
    { toFun := fun F x => F (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro F
    funext x
    change F (x * 1) = F x
    rw [mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro F
    funext x
    change F (x * (g * h)) = F (x * g * h)
    rw [mul_assoc]

def action : A →ₐ[ℤ] Module.End ℤ Space :=
  MonoidAlgebra.lift ℤ (Module.End ℤ Space) G translate

local instance spaceModule : Module A Space :=
  Module.compHom Space action.toRingHom

theorem single_apply (g : G) (n : ℤ) (F : Space) (x : G) :
    (MonoidAlgebra.single g n • F) x = n • F (x * g) := by
  change (action (MonoidAlgebra.single g n)) F x = _
  rw [action, MonoidAlgebra.lift_single]
  rfl

def post (s : R) : Space →ₗ[A] Space where
  toFun F x := F x * s
  map_add' F H := by funext x; exact add_mul _ _ _
  map_smul' c F := by
    funext x
    change (c • F) x * s = (c • (fun y => F y * s : Space)) x
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [add_smul, Pi.add_apply, add_mul, ha, hb]
    | single g n =>
      rw [single_apply, single_apply, smul_mul_assoc]

def v : Space := fun g => value g.val
def V : Submodule A Space := Submodule.span A {v}

def step : G := ⟨t, Subgroup.subset_closure (Set.mem_insert _ _)⟩
def light (s : R) (h : s ∈ labels) : G :=
  ⟨lamp s, Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨s, h, rfl⟩)⟩

theorem post_v (s : R) (h : s ∈ labels) :
    post s v = (MonoidAlgebra.single (light s h * step) (1 : ℤ) -
      MonoidAlgebra.single step 1) • v := by
  rw [sub_smul]
  funext x
  rw [Pi.sub_apply, single_apply, single_apply, one_smul, one_smul]
  exact (difference x.val s).symm

def restricted (s : R) (hs : s ∈ labels) : V →ₗ[A] V :=
  (post s).restrict (by
    intro F hF
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hF
    rw [map_smul, post_v s hs]
    exact V.smul_mem _ (V.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))))

theorem restricted_apply (s : R) (hs : s ∈ labels) (F : V) (x : G) :
    (restricted s hs F).val x = F.val x * s := rfl

def splitMap : V →ₗ[A] V × V :=
  (restricted (insertAt 0) (by simp [labels])).prod
    (restricted (insertAt 1) (by simp [labels]))

def joinMap : (V × V) →ₗ[A] V :=
  (restricted (read 0) (by simp [labels])).coprod
    (restricted (read 1) (by simp [labels]))

def square : V ≃ₗ[A] V × V :=
  LinearEquiv.ofLinearMap splitMap joinMap
    (by
      apply LinearMap.ext
      intro u
      apply Prod.ext
      · apply Subtype.ext
        funext x
        change (u.1.val x * read 0 + u.2.val x * read 1) * insertAt 0 = u.1.val x
        rw [add_mul, mul_assoc, mul_assoc, cancel 0 0 (by decide), cancel 1 0 (by decide)]
        simp
      · apply Subtype.ext
        funext x
        change (u.1.val x * read 0 + u.2.val x * read 1) * insertAt 1 = u.2.val x
        rw [add_mul, mul_assoc, mul_assoc, cancel 0 1 (by decide), cancel 1 1 (by decide)]
        simp)
    (by
      apply LinearMap.ext
      intro F
      apply Subtype.ext
      funext x
      change F.val x * insertAt 0 * read 0 + F.val x * insertAt 1 * read 1 = F.val x
      rw [mul_assoc, mul_assoc, ← mul_add, partition, mul_one])

def gen : V := ⟨v, Submodule.subset_span (Set.mem_singleton _)⟩

theorem nonzero : Nontrivial V := by
  refine ⟨gen, 0, ?_⟩
  intro h
  have ht := congrArg (fun F : V => F.val 1 (fun _ => (1 : ℤ)) 0) h
  exact one_ne_zero (α := ℤ) ht

theorem cyclic : Submodule.span A {gen} = ⊤ := by
  apply top_unique
  intro F _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp F.property
  exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩

end Shift

open Shift
theorem kourovka_8_50 :
    ∃ (G : Type) (_ : Group G),
      Group.FG G ∧ Subgroup.derivedSeries G 2 = ⊥ ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (MonoidAlgebra ℤ G) V),
        Nontrivial V ∧
        (∃ v : V, Submodule.span (MonoidAlgebra ℤ G) {v} = ⊤) ∧
        Nonempty (V ≃ₗ[MonoidAlgebra ℤ G] (V × V)) := by
  exact ⟨G, inferInstance, fg, metabelian, ↥V, inferInstance, inferInstance,
    nonzero, ⟨gen, cyclic⟩, ⟨square⟩⟩

end Neumann
