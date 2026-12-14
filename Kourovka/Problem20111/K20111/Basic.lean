import K20111.Induction
import K20111.Limit
import K20111.Core

noncomputable section
open MvPowerSeries
namespace K20111

variable {d e : ℕ} {f : R} {g h : G}

theorem O.subst_disp (hf : O d f) (hg : level e g) (he : 2 ≤ e) :
    O (d+e-1) (MvPowerSeries.subst g.val f - f) := by
  have H := hf.subst_diff g.deep (v := MvPowerSeries.X) (fun i => O.X i) hg (by omega)
  rw [subst_self] at H
  exact H

theorem deep_difference (g h : G) : Deep 2 (g.val-h.val) := by
  simpa only [sub_sub_sub_cancel_right] using (g.tangent.sub h.tangent)

theorem deep_right (g h u : G) (n : ℕ) (H : Deep n (g.val - h.val)) :
    Deep n ((g*u).val - (h*u).val) := by
  intro i
  have t := (H i).subst u.deep
  change O n (subst u.val (g i - h i)) at t
  rw [subst_sub u.hasSubst] at t
  exact t

theorem limit_raw (u : ℕ → G) (h : ∀ n, ∃ b, ∀ a ≥ b, Deep n ((u (a+1)).val - (u a).val)) :
    ∃ g : G, ∀ n, ∃ b, ∀ a ≥ b, Deep n (g.val - (u a).val) := by
  obtain ⟨v,hv⟩ := limitV (fun i => (u i).val) h
  obtain ⟨b,hb⟩ := hv 2
  exact ⟨⟨v,(hb b le_rfl).trans (u b).tangent⟩,hv⟩

private theorem leftInverseG (g : G) : ∃ h : G, h*g = 1 := by
  let T (h : G) : G := ⟨h.val - ((h*g).val-X), by
    rw [sub_right_comm]
    exact h.tangent.sub (h*g).tangent⟩
  have contract (u v : G) (n : ℕ) (h : Deep n (u.val-v.val)) :
      Deep (n+1) ((T u).val - (T v).val) := by
    intro i
    have k := ((h i).subst_disp (g := g) (e := 2) g.tangent le_rfl).neg
    change O (n+2-1) (-(subst g.val (u i - v i) - (u i - v i))) at k
    rw [subst_sub g.hasSubst] at k
    change O (n+1) (u i - (subst g.val (u i) - X i) - (v i - (subst g.val (v i) - X i)))
    convert k using 1 <;> first | omega | ring
  let u (a : ℕ) : G := T^[a] 1
  have su (a : ℕ) : u (a+1) = T (u a) := Function.iterate_succ_apply' _ _ _
  have steps (a : ℕ) : Deep a ((u (a+1)).val - (u a).val) := by
    induction a with
    | zero => exact fun _ => O.any _
    | succ a ih =>
      rw [su (a+1)]
      exact (contract _ _ a ih : Deep (a+1) ((T (u (a+1))).val - (T (u a)).val)) |>.trans
        (by rw [← su a, sub_self]; exact Deep.zero _)
  obtain ⟨v,hv⟩ := limit_raw u (fun n => ⟨n,fun a ha => (steps a).mono ha⟩)
  have fix : (T v).val = v.val := by
    apply deep_all
    intro n
    obtain ⟨b,hb⟩ := hv n
    have ht := (contract v (u b) n (hb b le_rfl)).mono (Nat.le_succ _)
    rw [← su] at ht
    exact ht.trans (hb (b+1) (by omega)).symm
  change v.val - ((v*g).val-X) = v.val at fix
  exact ⟨v,G.ext (sub_eq_zero.mp (sub_eq_self.mp fix))⟩

instance : Group G where
  inv g := (leftInverseG g).choose
  inv_mul_cancel g := (leftInverseG g).choose_spec

def Cmt (g h : G) : G := h*g*(g*h)⁻¹
def tailOpen : Prop := ∀ N : Subgroup G, N.Normal → N ≠ ⊥ →
  ∃ m, 2 ≤ m ∧ ∀ g : G, level m g → g ∈ N
def NormalIn (N : Subgroup G) (m : ℕ) : Prop :=
  ∀ g : G, level m g → ∀ a : G, a ∈ N → g*a*g⁻¹ ∈ N
def Scalable (N : Subgroup G) (m : ℕ) : Prop :=
  ∀ {d : ℕ} {v : V} {g : G}, 2 ≤ d → g ∈ N → symbol d g v →
  ∀ (i j : Bool) {r s : ℕ} {F H : R}, m ≤ r → m ≤ s → O r F → O s H →
    ∃ a ∈ N, symbol (d+r+s) a (vec j (F*H*v i))

theorem level_div_iff {d : ℕ} {g h : G} :
    level d (g*h⁻¹) ↔ Deep d (g.val - h.val) := by
  constructor
  · intro t
    simpa using deep_right (g*h⁻¹) 1 h d t
  · intro t
    have h' := deep_right g h h⁻¹ d t
    rw [mul_inv_cancel] at h'
    exact h'

theorem limitG (u : ℕ → G) (h : ∀ n, ∃ b, ∀ a ≥ b, level n (u (a+1) * (u a)⁻¹)) :
    ∃ g : G, ∀ n, ∃ b, ∀ a ≥ b, level n (g * (u a)⁻¹) := by
  simp only [level_div_iff] at h ⊢
  exact limit_raw u h
end K20111
