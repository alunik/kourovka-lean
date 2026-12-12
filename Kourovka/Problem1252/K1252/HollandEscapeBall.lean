import K1252.HollandEscapeRate
import K1252.Signs

/-!
On a fixed word ball pass to a subsequence with unchanged order. The secant
estimates then give the ratio condition of the finite realization lemma.
-/

set_option autoImplicit false
noncomputable section
namespace K1252.Path
open Filter Set Topology

variable {ι V D : Type} {L : ℕ}

theorem ordered_subsequence [Finite V] (x : ℕ → V → ℝ)
    (hx : ∀ n, Function.Injective (x n)) :
    ∃ (φ : ℕ → ℕ) (_ : LinearOrder V), StrictMono φ ∧ ∀ n, StrictMono (x (φ n)) := by
  let s : ℕ → V → V → Bool := fun n i j => decide (x n i < x n j)
  obtain ⟨u,hu⟩ := Finite.exists_infinite_fiber s
  have h : ∀ n, ∃ m > n, s m = u := by
    intro n
    obtain ⟨m,hm,hn⟩ := (Set.infinite_coe_iff.mp hu).exists_gt n
    exact ⟨m,hn,hm⟩
  obtain ⟨φ,hφ,hs⟩ := Nat.exists_strictMono_subsequence h
  refine ⟨φ,LinearOrder.lift' (x (φ 0)) (hx _),hφ,?_⟩
  intro n i j hij
  change x (φ 0) i < x (φ 0) j at hij
  have he := congrFun (congrFun ((hs 0).trans (hs n).symm) i) j
  exact of_decide_eq_true (he ▸ (show s (φ 0) i j = true from decide_eq_true hij) :
    s (φ n) i j = true)

theorem Action.injective_at_free {ρ : FreeGroup ι → ℝ → ℝ} (ha : Action ρ)
    {p : ℝ} (hf : FreePoint ρ p) : Function.Injective (fun v => ρ v p) := by
  intro u v huv
  by_contra hn
  apply hf (u * v⁻¹) (mt mul_inv_eq_one.mp hn)
  change ρ u p = ρ v p at huv
  rw [ha.mul, huv, ← ha.mul, mul_inv_cancel, ha.one]

namespace Diagram

def edge (i : ι) (v w : Ball ι L) : Prop := v.val * FreeGroup.of i = w.val

def base (ι : Type) (L : ℕ) : Ball ι L := ⟨1, Nat.zero_le L⟩

theorem unique (i : ι) (v w w' : Ball ι L)
    (h : edge i v w) (h' : edge i v w') : w = w' :=
  Subtype.ext ((show v.val * FreeGroup.of i = w.val from h).symm.trans h')

theorem read [LinearOrder D] (Y : ι → Perm D) (f : Ball ι L → D)
    (he : ∀ i v w, edge i v w → act (f v) (Y i) = f w) (v : Ball ι L) :
    walk Y (f (base ι L)) v.val = f v := by
  let : DecidableEq ι := Classical.decEq _
  have aux : ∀ l : List (ι × Bool), l.length ≤ L → ∀ w : Ball ι L, FreeGroup.mk l = w.val →
      walk Y (f (base ι L)) (FreeGroup.mk l) = f w := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ w hw
      change walk Y (f (base ι L)) 1 = _
      rw [walk_one]
      exact congrArg f (Subtype.ext hw)
    | append_singleton l a ih =>
      intro hl w hw
      have h : l.length ≤ L := by simp only [List.length_append,List.length_singleton] at hl; omega
      let u : Ball ι L := ⟨FreeGroup.mk l,FreeGroup.norm_mk_le.trans h⟩
      rw [← FreeGroup.mul_mk] at hw ⊢
      rw [walk_mul, ih h u rfl]
      rcases a with ⟨i,_|_⟩
      · change u.val * (FreeGroup.of i)⁻¹ = w.val at hw
        change walk Y (f u) (FreeGroup.of i)⁻¹ = f w
        apply (FreeGroup.lift Y (FreeGroup.of i)).unop.injective
        change walk Y (walk Y (f u) (FreeGroup.of i)⁻¹) (FreeGroup.of i) =
          walk Y (f w) (FreeGroup.of i)
        rw [← walk_mul,inv_mul_cancel,walk_one,walk_of]
        exact (he i w u (by unfold edge; rw [← hw,inv_mul_cancel_right])).symm
      · change walk Y (f u) (FreeGroup.of i) = f w
        rw [walk_of]
        exact he i u w hw
  have hh := aux v.val.toWord v.property v FreeGroup.mk_toWord
  rwa [FreeGroup.mk_toWord] at hh

variable {d : ι → ℝ → ℝ} {t p : ℕ → ℝ}

def trace (hd : ∀ i, Controlled (d i)) (t p : ℕ → ℝ) (n : ℕ) (w : Ball ι L) :=
  path hd (t n) w.val (p n)

theorem injective (hd : ∀ i, Controlled (d i))
    (hf : ∀ n, FreePoint (path hd (t n)) (p n)) (n : ℕ) :
    Function.Injective (trace (L := L) hd t p n) :=
  fun _ _ h => Subtype.ext ((path_action hd (t n)).injective_at_free (hf n) h)

theorem ratio (hd : ∀ i, Controlled (d i)) (ht : ∀ n, t n ∈ Ioc (0:ℝ) 1)
    (hf : ∀ n, FreePoint (path hd (t n)) (p n)) (hs : Escaping t p)
    (i : ι) (v w v' w' : Ball ι L) (he : edge i v w) (he' : edge i v' w') (hne : v ≠ v') :
    Tendsto (fun k => (trace hd t p k w - trace hd t p k w') /
      (trace hd t p k v - trace hd t p k v')) atTop (𝓝 1) := by
  obtain ⟨A,hA⟩ := word_bound hd v.val
  obtain ⟨B,hB⟩ := word_bound hd v'.val
  have hh := hs.slope (x := fun k => trace hd t p k v) (y := fun k => trace hd t p k v')
    ht (hd i) (fun k => hA (t k) (p k)) (fun k => hB (t k) (p k))
    (fun k => (injective hd hf k).ne hne)
  refine hh.congr fun k => ?_
  unfold trace
  unfold edge at he he'
  rw [← he,← he',(path_action hd (t k)).mul,(path_action hd (t k)).mul,path_letter hd
    ⟨(ht k).1.le, (ht k).2⟩,path_letter hd ⟨(ht k).1.le, (ht k).2⟩]

end Diagram
end K1252.Path

#print axioms K1252.Path.Diagram.ratio
#print axioms K1252.Path.Diagram.read
