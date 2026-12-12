import K2180.InflationNormalize
import K2180.InflationChain

/-! Completing the two-sheet action on the real line. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Sheets Set Function

def shift (n : ℤ) : Perm where
  toFun x := x + n/2
  invFun x := x - n/2
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _

def flip (n : ℤ) : Perm where
  toFun x := n/2 - x
  invFun x := n/2 - x
  left_inv x := sub_sub_cancel _ x
  right_inv x := sub_sub_cancel _ x

theorem shift_val (n : ℤ) (x : ℝ) : shift n x = x + n/2 := rfl
theorem flip_val (n : ℤ) (x : ℝ) : flip n x = n/2 - x := rfl

def AllGrid (G : Subgroup Perm) : Prop := ∀ n, shift n ∈ G ∧ flip n ∈ G

variable {G : Subgroup Perm}
structure Realization (A : Cloud G) (C : Cocycle G) where
  chart : Chart A.Spot
  π : ℝ → ℝ
  mono : Monotone π
  onto : Surjective π
  down : ∀ t, π (chart.e t) = A.down t
  lift : G →* Perm
  signed : ∀ g, Signed (lift g)
  sample : ∀ g t, lift g (chart.e t) = chart.e (A.send C g t)

namespace Realization
variable {A : Cloud G} {C : Cocycle G} (L : Realization A C)

theorem realize (A : Cloud G) (C : Cocycle G) (s : SignedGroup G) (D : Chart A.Spot) :
    ∃ L : Realization A C, L.chart = D := by
  choose f hf hcont hx using fun g : G => D.lift_exists (A.perm C s g) (A.signed C s g)
  have eval (g : G) (t : A.Spot) : f g (D.e t) = D.e (A.send C g t) := hx g t
  have mul (g h : G) : f (g*h) = f g * f h := by
    have h' : (⇑(f (g*h))) = f g ∘ f h := by
      apply D.ext (hcont _) ((hcont g).comp (hcont h))
      intro t
      rw [Function.comp_apply,eval,eval,eval,A.send_mul C s]
    exact Equiv.ext (congrFun h')
  obtain ⟨hm,ho,_⟩ := D.collapse A.down A.down_mono A.down_hits
  exact ⟨⟨D,D.fill A.down,hm,ho,D.fill_sample _ A.down_mono,MonoidHom.mk' f mul,hf,eval⟩,rfl⟩

theorem cont : Continuous L.π := L.mono.continuous_of_surjective L.onto
theorem continuous (g : G) : Continuous (L.lift g) := Signed.cont (L.signed g)

theorem proj (s : SignedGroup G) (g : G) (x : ℝ) : L.π (L.lift g x) = g.val (L.π x) := by
  have h : L.π ∘ L.lift g = g.val ∘ L.π := by
    apply L.chart.ext (L.cont.comp (L.continuous g)) ((Signed.cont (s g)).comp L.cont)
    intro t
    rw [Function.comp_apply,Function.comp_apply,L.sample,L.down,L.down,A.send_down]
  exact congrFun h x

theorem mono_lift {g : G} (h : pos g) : StrictMono (L.lift g) := by
  rcases L.signed g with hm|ha
  · exact hm
  obtain ⟨t,_⟩ := L.chart.hits 0 1 zero_lt_one
  obtain ⟨u,k⟩ := exists_gt t
  have bad := ha (L.chart.strict k)
  rw [L.sample,L.sample] at bad
  exact False.elim ((L.chart.strict (A.send_mono C h k)).asymm bad)

theorem anti_lift {g : G} (h : neg g) : StrictAnti (L.lift g) := by
  rcases L.signed g with hm|ha
  · obtain ⟨t,_⟩ := L.chart.hits 0 1 zero_lt_one
    obtain ⟨u,k⟩ := exists_gt t
    have bad := hm (L.chart.strict k)
    rw [L.sample,L.sample] at bad
    exact False.elim (bad.asymm (L.chart.strict (A.send_anti C h k)))
  exact ha

theorem lift_mul (a b : G) (x : ℝ) : L.lift (a*b) x = L.lift a (L.lift b x) := by
  rw [map_mul]; rfl

theorem lift_inv (a : G) (x : ℝ) : L.lift a⁻¹ x = (L.lift a).symm x := by
  rw [map_inv]; rfl

theorem lift_one (x : ℝ) : L.lift 1 x = x := by rw [map_one]; rfl

theorem lift_germ (s : SignedGroup G) {g h : G} {U : Set ℝ} (ho : IsOpen U)
    (e : EqOn g.val h.val U) : EqOn (L.lift g) (L.lift h) (L.π ⁻¹' U) := by
  apply L.chart.local_eq (L.continuous g) (L.continuous h) (ho.preimage L.cont)
  intro t ht
  rw [mem_preimage,L.down] at ht
  have m : LocalId (h⁻¹*g) (A.down t) := by
    unfold LocalId
    filter_upwards [ho.mem_nhds ht] with y hy
    rw [mul_val,inv_val,e hy,Equiv.symm_apply_apply]; rfl
  have v := L.sample (h⁻¹*g) t
  rw [A.send_local C s m,L.lift_mul,L.lift_inv] at v
  exact (L.lift h).symm_apply_eq.mp v

variable (j : AllGrid G)
def tr (n : ℤ) : G := ⟨shift n,(j n).1⟩
def rv (n : ℤ) : G := ⟨flip n,(j n).2⟩

theorem tr_apply (n : ℤ) (x : ℝ) : (tr j n).val x = x + n/2 := rfl
theorem rv_apply (n : ℤ) (x : ℝ) : (rv j n).val x = n/2 - x := rfl

theorem tr_pos (n : ℤ) : pos (tr j n) := by
  intro x y h
  rw [tr_apply,tr_apply]; linarith

theorem rv_neg (n : ℤ) : neg (rv j n) := by
  intro x y h
  rw [rv_apply,rv_apply]; linarith

theorem tr_add (n m : ℤ) : tr j (n+m) = tr j n * tr j m := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [mul_val,tr_apply,tr_apply,tr_apply]; push_cast; ring

theorem tr_zero : tr j 0 = 1 := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [tr_apply,one_val]; simp

theorem rv_rv : rv j 0 * rv j 0 = 1 := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [mul_val,rv_apply,rv_apply,one_val]; ring

theorem rv_tr (n : ℤ) : rv j 0 * tr j n = tr j (-n) * rv j 0 := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [mul_val,mul_val,rv_apply,tr_apply,tr_apply,rv_apply]; push_cast; ring

theorem rv_trivial (n : ℤ) : rv j n = tr j n * rv j 0 := by
  apply Subtype.ext
  apply Equiv.ext; intro x
  rw [mul_val,rv_apply,tr_apply,rv_apply]; push_cast; ring

def shifts (s : SignedGroup G) : Shifts where
  T n := {toEquiv := L.lift (tr j n),map_rel_iff' := (L.mono_lift (tr_pos j n)).le_iff_le}
  unit x := by
    change L.lift (tr j 0) x = x
    rw [tr_zero,L.lift_one]
  prod n m x := by
    change L.lift (tr j (n+m)) x = L.lift (tr j n) (L.lift (tr j m) x)
    rw [tr_add,L.lift_mul]
  π := L.π
  mono := L.mono
  proj n x := L.proj s (tr j n) x

structure Normalized : Prop where
  translations : ∀ n x, L.lift (tr j n) x = x + n/2
  reflections : ∀ n x, L.lift (rv j n) x = n/2 - x

include L in
theorem normalize (s : SignedGroup G) : ∃ M : Realization A C, M.Normalized j := by
  obtain ⟨H,ht,hr⟩ := (L.shifts j s).normalize (L.lift (rv j 0)) (L.anti_lift (rv_neg j 0))
    (fun x => by rw [← L.lift_mul,rv_rv,L.lift_one]) (fun n x => by
      change L.lift (rv j 0) (L.lift (tr j n) x) = L.lift (tr j (-n)) (L.lift (rv j 0) x)
      rw [← L.lift_mul,rv_tr,L.lift_mul])
  have tt (n : ℤ) (x : ℝ) : H (L.lift (tr j n) x) = H x + n/2 := ht n x
  have hit : Hits (H ∘ L.chart.e) := by
    intro a b hab
    obtain ⟨t,l,r⟩ := L.chart.hits _ _ (H.symm.strictMono hab)
    exact ⟨t,H.symm_apply_lt.mp l,H.lt_symm_apply.mp r⟩
  let D : Chart A.Spot := ⟨H ∘ L.chart.e,H.strictMono.comp L.chart.strict,hit⟩
  obtain ⟨M,hM⟩ := realize A C s D
  have he (t : A.Spot) : M.chart.e t = H (L.chart.e t) := by rw [hM]; rfl
  refine ⟨M,⟨?_,?_⟩⟩
  · intro n
    have h : ⇑(M.lift (tr j n)) = (fun x : ℝ => x+n/2) := by
      apply M.chart.ext (M.continuous _) (continuous_id.add continuous_const)
      intro t
      change M.lift (tr j n) (M.chart.e t) = M.chart.e t + n/2
      rw [M.sample,he,he,← L.sample,tt]
    exact congrFun h
  · intro n
    have h : ⇑(M.lift (rv j n)) = (fun x : ℝ => n/2-x) := by
      apply M.chart.ext (M.continuous _) (continuous_const.sub continuous_id)
      intro t
      change M.lift (rv j n) (M.chart.e t) = n/2 - M.chart.e t
      rw [M.sample,he,he,← L.sample,rv_trivial,L.lift_mul,tt,hr]
      ring
    exact congrFun h

theorem normalized_exists (A : Cloud G) (C : Cocycle G) (s : SignedGroup G)
    (j : AllGrid G) : ∃ M : Realization A C, M.Normalized j := by
  obtain ⟨D⟩ := chart_exists A.Spot
  obtain ⟨M,_⟩ := realize A C s D
  exact M.normalize j s

end Realization
#print axioms Realization.normalized_exists
#print axioms Realization.lift_germ
end K2180.Inflation
