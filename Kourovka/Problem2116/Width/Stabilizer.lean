import Width.Next
import Width.Encode
import Mathlib.Algebra.Group.Units.Equiv

noncomputable section
namespace Width
namespace Stab

/-- Permutation action of the stabilizer. -/
def act : B →* Equiv.Perm X := G.subtype.comp B.subtype

theorem act_inj : Function.Injective act :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem act_low (b : B) (n : ℕ) (x : X) : Low n (act b x) ↔ Low n x := by
  apply low_iff b.val
  have hb : b.val.val o = o := b.property
  rw [hb]
  exact fun _ _ => rfl

theorem act_top (b : B) (n : ℕ) (x : X) (hx : Low n x) :
    (act b x).1 n = x.1 n :=
  fixed_digit _ b.property _ _ hx

/-- `n` is the position immediately below the last nonidentity digit. -/
def Peak (n : ℕ) (x : X) := Low (n+1) x ∧ x.1 (n+1) ≠ 1

theorem lower {n : ℕ} {x : X} (hx : Low (n+1) x) (ht : x.1 (n+1) = 1) : Low n x := by
  intro i hi
  rcases (show i = n+1 ∨ n+1 < i by omega) with rfl | h
  · exact ht
  · exact hx i h

theorem peak_exists (x : X) (h : ¬Low 0 x) : ∃ n, Peak n x := by
  obtain ⟨m, hm⟩ := x.property
  change Low m x at hm
  induction m with
  | zero => exact (h hm).elim
  | succ m ih =>
    by_cases ht : x.1 (m+1) = 1
    · exact ih (lower hm ht)
    · exact ⟨m, hm, ht⟩

theorem peak_unique {n m : ℕ} {x : X} (hn : Peak n x) (hm : Peak m x) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact (hm.2 (hn.1 _ (Nat.succ_lt_succ h))).elim
  · exact h
  · exact (hn.2 (hm.1 _ (Nat.succ_lt_succ h))).elim

theorem act_peak (b : B) {n : ℕ} {x : X} (hx : Peak n x) : Peak n (act b x) :=
  ⟨(act_low b _ _).2 hx.1, fun h => hx.2 ((act_top b _ _ hx.1).symm.trans h)⟩

theorem fixed_low (b : B) (x : X) (h : Low 0 x) : act b x = x := by
  apply Subtype.ext
  funext i
  exact act_top b i x (fun j hj => h j (by omega))

def colour (x : X) : F := by
  classical
  exact if h : ∃ n, Peak n x then x.1 h.choose 1 else 1

theorem colour_peak {x : X} {n : ℕ} (hx : Peak n x) : colour x = x.1 n 1 := by
  have h : ∃ n, Peak n x := ⟨n, hx⟩
  unfold colour
  rw [dite_eq_left h, peak_unique h.choose_spec hx]

/-- An element acts by the same left shift of F on every next digit. -/
def Shift (w : F) (b : B) : Prop :=
  ∀ n x, Peak n x → ∀ z : F, (act b x).1 n z = w * x.1 n z

theorem shift_mul {v w : F} {a b : B} (ha : Shift v a) (hb : Shift w b) :
    Shift (v*w) (a*b) := by
  intro n x hx z
  rw [map_mul, Equiv.Perm.mul_apply, ha n _ (act_peak b hx), hb n x hx, mul_assoc]

theorem shift_inv {w : F} {b : B} (hb : Shift w b) : Shift w⁻¹ b⁻¹ := by
  intro n x hx z
  have h := hb n _ (act_peak b⁻¹ hx) z
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h
  exact (inv_mul_eq_iff_eq_mul.mpr h).symm

theorem shift_lift {s : ℕ → B} (hs : ∀ i, Shift (FreeGroup.of i) (s i)) (w : F) :
    Shift w (FreeGroup.lift s w) := by
  induction w using FreeGroup.induction_on with
  | one =>
    rw [map_one]
    intro n x _ z
    rw [map_one, one_mul]
    rfl
  | of i => rw [FreeGroup.lift_apply_of]; exact hs i
  | inv_of i ih => rw [map_inv]; exact shift_inv ih
  | mul v w hv hw => rw [map_mul]; exact shift_mul hv hw

theorem lift_act (s : ℕ → B) (w : F) :
    act (FreeGroup.lift s w) = FreeGroup.lift (act ∘ s) w := by
  apply FreeGroup.lift_unique (act.comp (FreeGroup.lift s))
  intro i
  simp

theorem shift_action {w : F} {b : B} (hb : Shift w b) (x : X) (hx : ¬Low 0 x) :
    ¬Low 0 (act b x) ∧ colour (act b x) = w * colour x := by
  obtain ⟨n, hn⟩ := peak_exists x hx
  refine ⟨fun h => hx ((act_low b _ _).1 h), ?_⟩
  rw [colour_peak (act_peak b hn), colour_peak hn]
  exact hb n x hn 1

theorem fix_lower {b : B} (hb : Shift 1 b) (n : ℕ) (x : X) (hx : Low (n+1) x) :
    (act b x).1 n = x.1 n := by
  by_cases ht : x.1 (n+1) = 1
  · exact act_top b n x (lower hx ht)
  · apply Equiv.ext
    intro z
    exact (hb n x ⟨hx, ht⟩ z).trans (one_mul _)

theorem low_of_diff {n : ℕ} {x y : X} (ha : Agree n x y) (hd : colour x ≠ colour y) :
    Low (n+1) x := by
  by_contra h
  obtain ⟨m, hm⟩ := peak_exists x (fun hl => h (fun j hj => hl j (by omega)))
  have hnm : n < m := by
    by_contra hn
    exact h (fun j hj => hm.1 j (by omega))
  have hy : Peak m y := by
    refine ⟨fun j hj => (ha j (by omega)).symm.trans (hm.1 j hj), ?_⟩
    rw [← ha (m+1) (by omega)]
    exact hm.2
  apply hd
  rw [colour_peak hm, colour_peak hy, ha m hnm]

/-- Gluing stabilizer elements by colour preserves every label. -/
theorem glue_pres (u : Equiv.Perm X) (v : F → B) (hv : ∀ w, Shift 1 (v w))
    (hu : ∀ x, u x = act (v (colour x)) x) : Pres u := by
  intro n x y ha
  rw [hu, hu]
  by_cases hc : colour x = colour y
  · rw [hc]
    exact keep _ n x y ha
  · have hx := low_of_diff ha hc
    have hy := low_of_diff (n := n) (x := y) (y := x) (fun i hi => (ha i hi).symm) (Ne.symm hc)
    constructor
    · intro i hi
      have hxi : Low i x := fun j hj => hx j (by omega)
      have hyi : Low i y := fun j hj => hy j (by omega)
      rw [act_top _ i x hxi, act_top _ i y hyi, ha i hi]
    · rw [fix_lower (hv _) n x hx, fix_lower (hv _) n y hy]

def delta (s t : ℕ → B) (w : F) : B :=
  FreeGroup.lift s w * (FreeGroup.lift t w)⁻¹

theorem delta_shift {s t : ℕ → B} (hs : ∀ i, Shift (FreeGroup.of i) (s i))
    (ht : ∀ i, Shift (FreeGroup.of i) (t i)) (w : F) : Shift 1 (delta s t w) := by
  have h := shift_mul (shift_lift hs w) (shift_inv (shift_lift ht w))
  rw [mul_inv_cancel] at h
  exact h

theorem delta_act (s t : ℕ → B) (w : F) :
    act (delta s t w) = FreeGroup.lift (act ∘ s) w * (FreeGroup.lift (act ∘ t) w)⁻¹ := by
  rw [delta, map_mul, map_inv, lift_act, lift_act]

/-- The coding conjugator is itself an element of the stabilizer. -/
theorem simultaneous (s t : ℕ → B) (hs : ∀ i, Shift (FreeGroup.of i) (s i))
    (ht : ∀ i, Shift (FreeGroup.of i) (t i)) :
    ∃ u : B, ∀ i, u * s i * u⁻¹ = t i := by
  obtain ⟨u, hc, hu, hu'⟩ := code_full (fun x : X => ¬ Low 0 x) colour (act ∘ s) (act ∘ t)
    (fun i x hx => shift_action (hs i) x hx) (fun i x hx => shift_action (ht i) x hx)
    (fun i x hx => fixed_low (s i) x (not_not.mp hx))
    (fun i x hx => fixed_low (t i) x (not_not.mp hx))
  have eu : ∀ x, u x = act (delta t s (colour x)) x := by
    intro x
    rw [hu, delta_act]
  have eu' : ∀ x, u⁻¹ x = act (delta s t (colour x)) x := by
    intro x
    rw [hu', delta_act]
  let g : G := ⟨u, glue_pres u _ (delta_shift ht hs) eu, glue_pres u⁻¹ _ (delta_shift hs ht) eu'⟩
  have hg : g ∈ B := (eu o).trans (fixed_low _ o (fun _ _ => rfl))
  refine ⟨⟨g, hg⟩, fun i => act_inj ?_⟩
  rw [map_mul, map_mul, map_inv]
  exact hc i

/-- Read off the action on a next digit by testing at the point where
all digits below the top are the identity. -/
def refPt (n : ℕ) (h : H) : X := (move (n+1) h).val o

def trans (b : B) (i : ℕ × H) : H := (act b (refPt i.1 i.2)).1 i.1

theorem ref_agree {n : ℕ} {x : X} (hx : Peak n x) :
    Agree n (refPt n (x.1 (n+1))) x := by
  intro i hi
  unfold refPt
  by_cases he : i = n+1
  · rw [he, move_at]
    exact mul_one _
  · rw [move_off _ _ _ _ he, hx.1 i (by omega)]
    rfl

theorem extract (b : B) (n : ℕ) (x : X) (hx : Peak n x) :
    (act b x).1 n = trans b (n, x.1 (n+1)) * x.1 n := by
  have h := (keep b.val n _ x (ref_agree hx)).2
  have h1 : (refPt n (x.1 (n+1))).1 n = 1 := move_off _ _ _ _ (by omega)
  rw [h1, inv_one, one_mul] at h
  exact inv_mul_eq_iff_eq_mul.mp h

theorem extract_kernel (b : B) : Shift 1 (b * (nextHom (trans b))⁻¹) := by
  have he (n : ℕ) (x : X) (hx : Peak n x) :
      (act b x).1 n = (act (nextHom (trans b)) x).1 n :=
    (extract b n x hx).trans (next_apply (trans b) n x hx.1 hx.2).symm
  intro n x hx z
  rw [map_mul, Equiv.Perm.mul_apply, he _ _ (act_peak _ hx), ← Equiv.Perm.mul_apply,
    ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, one_mul]

/-- Simultaneously apply a free generator to each next digit. -/
def generator (i : ℕ) : B := nextHom fun _ => Equiv.mulLeft (FreeGroup.of i : F)

theorem generator_shift (i : ℕ) : Shift (FreeGroup.of i) (generator i) := by
  intro n x hx z
  change ((nextHom (fun _ => Equiv.mulLeft (FreeGroup.of i : F))).val.val x).1 n z = _
  rw [next_apply _ n x hx.1 hx.2]
  rfl

/-- Elements fixing all next digits have bounded length, by encoding any
sequence of them as commutators with one common element. -/
theorem kernel_bound (l : B → ℕ) (hl : IsLen l) : ∃ L, ∀ b, Shift 1 b → l b ≤ L := by
  by_contra h
  have ex (i : ℕ) : ∃ b, Shift 1 b ∧ 2 * l (generator i) + i < l b := by
    by_contra hh
    apply h
    refine ⟨2 * l (generator i) + i, fun b hb => ?_⟩
    exact le_of_not_gt (fun hgt => hh ⟨b, hb, hgt⟩)
  let k (i : ℕ) := (ex i).choose
  have hk (i : ℕ) : Shift 1 (k i) ∧ 2 * l (generator i) + i < l (k i) := (ex i).choose_spec
  let t (i : ℕ) := k i * generator i
  have ht (i : ℕ) : Shift (FreeGroup.of i) (t i) := by
    have hh := shift_mul (hk i).1 (generator_shift i)
    rw [one_mul] at hh
    exact hh
  obtain ⟨u, hu⟩ := simultaneous generator t generator_shift ht
  let i := 2 * l u
  have he : u * generator i * u⁻¹ * (generator i)⁻¹ = k i := by
    rw [hu]
    exact mul_inv_cancel_right _ _
  have h₁ := hl.mul (u * generator i * u⁻¹) (generator i)⁻¹
  rw [he, hl.inv] at h₁
  have h₂ := hl.mul (u * generator i) u⁻¹
  rw [hl.inv] at h₂
  have h₃ := hl.mul u (generator i)
  have h₄ := (hk i).2
  omega

theorem pull {A D : Type} [Group A] [Group D] {l : D → ℕ}
    (hl : IsLen l) (f : A →* D) : IsLen (fun x => l (f x)) := by
  constructor
  · intro a
    rw [map_inv, hl.inv]
  · intro a b
    rw [map_mul]
    exact hl.mul _ _

end Stab

open Stab

/-- Factor each stabilizer element into one fixing every next digit and one
coming from a direct power of the symmetric group. -/
theorem stab_bound (symm : ∀ I : Type, Strong (I → H)) (l : G → ℕ) (hl : IsLen l) :
    ∃ L, ∀ b ∈ B, l b ≤ L := by
  let lB : B → ℕ := fun b => l b.val
  have hlB : IsLen lB := pull hl B.subtype
  obtain ⟨L, hL⟩ := kernel_bound lB hlB
  obtain ⟨M, hM⟩ := symm (ℕ × H) _ (pull hlB nextHom)
  refine ⟨L + M, fun b hb => ?_⟩
  let a : B := ⟨b, hb⟩
  have hg := hlB.mul (a * (nextHom (trans a))⁻¹) (nextHom (trans a))
  rw [inv_mul_cancel_right] at hg
  exact hg.trans (Nat.add_le_add (hL _ (extract_kernel a)) (hM _))

end Width
