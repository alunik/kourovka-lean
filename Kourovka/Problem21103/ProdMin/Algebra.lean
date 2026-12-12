import ProdMin.Reduction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Binary words, their adjoint monoid and its group of units
We retain only units, so construction of the group does not require a nilpotency bound.
The basis vector indexed by the empty word is the extra annihilator.
-/

noncomputable section

namespace ProdMin.WordAlg

abbrev F := ZMod 2
abbrev Vec (A : Alphabet) := List A.I →₀ F

variable {A : Alphabet}

def atom (w : List A.I) : Vec A := Finsupp.single w 1

def elt : Option (List A.I) → Vec A
  | none => 0
  | some w => atom w

@[simp] lemma elt_none : elt (A := A) none = 0 := rfl
@[simp] lemma elt_some (w : List A.I) : elt (some w) = atom w := rfl

lemma F_binary (x : F) : x ≠ 0 → x = 1 := by
  exact (show ∀ y : ZMod 2, y ≠ 0 → y = 1 from by decide) x

@[simp] lemma atom_add (w : List A.I) : atom w + atom w = 0 := by
  rw [atom, ← Finsupp.single_add]
  rw [show (1 : F) + 1 = 0 from by decide, Finsupp.single_zero]

@[simp] lemma atom_ne_zero (w : List A.I) : atom w ≠ 0 := by
  simp [atom]

lemma lin_sum {M : Type} [AddCommMonoid M] [Module F M] (f : List A.I → M) (a : Vec A) :
    Finsupp.linearCombination F f a = ∑ w ∈ a.support, f w := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [F_binary _ (Finsupp.mem_support_iff.mp hw), one_smul]

lemma vec_sum (a : Vec A) : a = ∑ w ∈ a.support, atom w := by
  rw [← lin_sum]
  suffices Finsupp.linearCombination F (atom (A := A)) = LinearMap.id from by rw [this]; rfl
  apply Finsupp.lhom_ext
  intro i c
  simp [atom]

variable (R : Reduction A) (n : ℕ)

def pair (u v : List A.I) : Option (List A.I) :=
  if u = [] ∨ v = [] then none else R.red n (u ++ v)

@[simp] lemma pair_nil_left (v : List A.I) : pair R n [] v = none := by simp [pair]
@[simp] lemma pair_nil_right (u : List A.I) : pair R n u [] = none := by simp [pair]

lemma pair_left (u v w : List A.I) (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) :
    (pair R n u v).bind (fun b => pair R n b w) = R.red n ((u ++ v) ++ w) := by
  have huv : u ++ v ≠ [] := by simp [hu]
  rw [pair, ite_eq_right (by simp [hu,hv])]
  by_cases h : R.red n (u ++ v) = some (u ++ v)
  · simp [h, pair, huv, hw]
  rw [R.deadL _ _ _ huv hw h]
  cases hs : R.red n (u ++ v) with
  | none => rfl
  | some b =>
    rcases R.result _ _ _ hs with rfl | rfl
    · simp
    · exact (h hs).elim

lemma pair_right (u v w : List A.I) (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) :
    (pair R n v w).bind (pair R n u) = R.red n (u ++ (v ++ w)) := by
  have hvw : v ++ w ≠ [] := by simp [hv]
  rw [pair, ite_eq_right (by simp [hv,hw])]
  by_cases h : R.red n (v ++ w) = some (v ++ w)
  · simp [h, pair, hvw, hu]
  rw [R.deadR _ _ _ hu hvw h]
  cases hs : R.red n (v ++ w) with
  | none => rfl
  | some b =>
    rcases R.result _ _ _ hs with rfl | rfl
    · simp
    · exact (h hs).elim

lemma pair_assoc (u v w : List A.I) :
    (pair R n u v).bind (fun b => pair R n b w) =
      (pair R n v w).bind (pair R n u) := by
  by_cases hu : u = []
  · subst u; cases h : pair R n v w <;> simp
  by_cases hv : v = []
  · subst v; simp
  by_cases hw : w = []
  · subst w; cases h : pair R n u v <;> simp
  rw [pair_left R n _ _ _ hu hv hw, pair_right R n _ _ _ hu hv hw, List.append_assoc]

def prod : Vec A →ₗ[F] Vec A →ₗ[F] Vec A :=
  Finsupp.linearCombination F fun u =>
    Finsupp.linearCombination F fun v => elt (pair R n u v)

@[simp] lemma prod_atom (u v : List A.I) :
    prod R n (atom u) (atom v) = elt (pair R n u v) := by
  simp [prod, atom]

lemma prod_sum (a b : Vec A) :
    prod R n a b = ∑ u ∈ a.support, ∑ v ∈ b.support, elt (pair R n u v) := by
  rw [prod, lin_sum, LinearMap.sum_apply]
  simp only [lin_sum]

lemma prod_assoc_atom (u v w : List A.I) :
    prod R n (prod R n (atom u) (atom v)) (atom w) =
      prod R n (atom u) (prod R n (atom v) (atom w)) := by
  have h := pair_assoc R n u v w
  rw [prod_atom, prod_atom R n v w]
  cases h₁ : pair R n u v <;> cases h₂ : pair R n v w <;>
    simp [h₁, h₂] at h ⊢ <;> first | simp [h] | simp [← h]

lemma prod_assoc (a b c : Vec A) :
    prod R n (prod R n a b) c = prod R n a (prod R n b c) := by
  conv_lhs => rw [vec_sum a, vec_sum b, vec_sum c]
  conv_rhs => rw [vec_sum a, vec_sum b, vec_sum c]
  simp only [map_sum, LinearMap.sum_apply, prod_assoc_atom]


def proj : Vec A →ₗ[F] Vec A :=
  Finsupp.linearCombination F fun u => elt (R.red n u)

@[simp] lemma proj_atom (u : List A.I) : proj R n (atom u) = elt (R.red n u) := by
  simp [proj, atom]

lemma proj_elt (w : List A.I) : proj R n (elt (R.red (n+1) w)) = elt (R.red n w) := by
  by_cases h : R.red (n+1) w = some w
  · rw [h, elt_some, proj_atom]
  rw [R.lower n w h]
  cases hs : R.red (n+1) w with
  | none => simp
  | some b =>
    rcases R.result _ _ _ hs with rfl | rfl
    · simp [R.empty]
    · exact (h hs).elim

lemma prod_nil_left (a : Vec A) : prod R n (atom []) a = 0 := by
  rw [vec_sum a, map_sum]
  simp

lemma prod_nil_right (a : Vec A) : prod R n a (atom []) = 0 := by
  rw [vec_sum a, map_sum, LinearMap.sum_apply]
  simp

lemma proj_prod_atom (u v : List A.I) :
    proj R n (prod R (n+1) (atom u) (atom v)) =
      prod R n (proj R n (atom u)) (proj R n (atom v)) := by
  rw [prod_atom, proj_atom, proj_atom]
  by_cases hu : u = []
  · subst u; simp [R.empty]
  by_cases hv : v = []
  · subst v; simp [R.empty]
  rw [pair, ite_eq_right (by simp [hu, hv]), proj_elt]
  by_cases h : R.red n u = some u
  · rw [h, elt_some]
    by_cases j : R.red n v = some v
    · simp [j, pair, hu, hv]
    rw [R.deadR _ _ _ hu hv j]
    cases hs : R.red n v with
    | none => simp
    | some b =>
      rcases R.result _ _ _ hs with rfl | rfl
      · simp [prod_nil_right]
      · exact (j hs).elim
  rw [R.deadL _ _ _ hu hv h]
  cases hs : R.red n u with
  | none => simp
  | some b =>
    rcases R.result _ _ _ hs with rfl | rfl
    · simp [prod_nil_left]
    · exact (h hs).elim

lemma proj_prod (a b : Vec A) :
    proj R n (prod R (n+1) a b) = prod R n (proj R n a) (proj R n b) := by
  rw [vec_sum a, vec_sum b]
  simp only [map_sum, LinearMap.sum_apply, proj_prod_atom]

def Supported (P : List A.I → Prop) (a : Vec A) : Prop := ∀ w ∈ a.support, P w

variable {P : List A.I → Prop} {a b : Vec A}

lemma supported_zero : Supported P (0 : Vec A) := by simp [Supported]

lemma supported_atom {u : List A.I} (hu : P u) : Supported P (atom u) := by
  simpa [Supported, atom] using hu

lemma Supported.add (ha : Supported P a) (hb : Supported P b) : Supported P (a + b) := by
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact ha w h
  · exact hb w h

lemma supported_sum {ι : Type} (s : Finset ι) (f : ι → Vec A)
    (hf : ∀ i ∈ s, Supported P (f i)) : Supported P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (supported_zero (P := P))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).add (ih fun j h => hf j (Finset.mem_insert_of_mem h))

lemma supported_elt (h : P []) (w : List A.I) (hw : R.red n w = some w → P w) :
    Supported P (elt (R.red n w)) := by
  cases hr : R.red n w with
  | none => exact supported_zero
  | some b =>
    rcases R.result _ _ _ hr with rfl | rfl
    · exact supported_atom h
    · exact supported_atom (hw hr)

lemma supported_prod (ha : Supported P a) (hb : Supported P b)
    (h : P []) (hp : ∀ u v, P u → P v → R.red n (u ++ v) = some (u ++ v) → P (u ++ v)) :
    Supported P (prod R n a b) := by
  rw [prod_sum]
  refine supported_sum _ _ fun u hu => supported_sum _ _ fun v hv => ?_
  unfold pair
  split
  · exact supported_zero
  · exact supported_elt R n h _ (hp u v (ha _ hu) (hb _ hv))

def Good (w : List A.I) : Prop := w = [] ∨ R.red n w = some w

structure Adj (R : Reduction A) (n : ℕ) where
  val : Vec A
  ok : Supported (Good R n) val

@[ext] lemma Adj.ext {a b : Adj R n} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

instance : One (Adj R n) := ⟨⟨0, supported_zero⟩⟩

instance : Mul (Adj R n) where
  mul a b :=
    ⟨a.val + b.val + prod R n a.val b.val, (a.ok.add b.ok).add
      (supported_prod R n a.ok b.ok (.inl rfl) fun _ _ _ _ h => .inr h)⟩

@[simp] lemma val_one : (1 : Adj R n).val = 0 := rfl
lemma val_mul (a b : Adj R n) :
    (a*b).val = a.val + b.val + prod R n a.val b.val := rfl

instance : Monoid (Adj R n) where
  one_mul a := by apply Adj.ext; simp [val_mul]
  mul_one a := by apply Adj.ext; simp [val_mul]
  mul_assoc a b c := by
    apply Adj.ext
    simp only [val_mul, map_add, LinearMap.add_apply, prod_assoc]
    ac_rfl

def lower : Adj R (n+1) →* Adj R n where
  toFun a := ⟨proj R n a.val, by
    rw [proj, lin_sum]
    exact supported_sum _ _ fun w _ =>
      supported_elt R n (P := Good R n) (.inl rfl) w (fun h => .inr h)⟩
  map_one' := by apply Adj.ext; exact map_zero (proj R n)
  map_mul' a b := by
    apply Adj.ext
    change proj R n (a.val + b.val + prod R (n+1) a.val b.val) =
      proj R n a.val + proj R n b.val + prod R n (proj R n a.val) (proj R n b.val)
    rw [map_add, map_add, proj_prod]

abbrev N := (Adj R n)ˣ

def h : N R (n+1) →* N R n := Units.map (lower R n)

def basic (w : List A.I) (hw : Good R n w) (hs : pair R n w w = none) : N R n :=
  let b : Adj R n := ⟨atom w, supported_atom hw⟩
  have e : b*b = 1 := by
    apply Adj.ext
    simp [b, val_mul, hs]
  ⟨b, b, e, e⟩

def z : N R n := basic R n [] (.inl rfl) (by simp)

def x (i : A.I) : N R n :=
  basic R n [i] (.inr (R.single _ _)) (by simp [pair, R.sq])

def val (a : N R n) : Vec A := a.val.val

lemma val_inj {a b : N R n} (h : val R n a = val R n b) : a = b :=
  Units.ext (Adj.ext R n h)

@[simp] lemma val_id : val R n 1 = 0 := rfl
@[simp] lemma val_z : val R n (z R n) = atom [] := rfl
@[simp] lemma val_x (i : A.I) : val R n (x R n i) = atom [i] := rfl
@[simp] lemma val_xinv (i : A.I) : val R n (x R n i)⁻¹ = atom [i] := rfl
@[simp] lemma val_h (a : N R (n+1)) : val R n (h R n a) = proj R n (val R (n+1) a) := rfl

lemma val_star (a b : N R n) :
    val R n (a*b) = val R n a + val R n b + prod R n (val R n a) (val R n b) := rfl

lemma nz : z R n ≠ 1 := by
  intro he
  have t := congrArg (val R n) he
  simp at t

lemma xne (i : A.I) : x R n i ≠ 1 := by
  intro he
  have t := congrArg (val R n) he
  simp at t

lemma hz : h R n (z R (n+1)) = 1 := by apply val_inj; simp [R.empty]

lemma bond (i : A.I) : h R n (x R (n+1) i) = x R n i := by apply val_inj; simp [R.single]

def view (a : N R n) : Finset (List A.I) := (val R n a).support.erase []

lemma live (a : N R n) (w : List A.I) (hw : w ∈ view R n a) :
    w ≠ [] ∧ R.red n w = some w := by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hw
  exact ⟨hne, (a.val.ok _ hm).resolve_left hne⟩

lemma nonempty (a : N R n) (ha : a ≠ 1) (haz : a ≠ z R n) : (view R n a).Nonempty := by
  by_contra h0
  have h : ∀ w : List A.I, w ≠ [] → val R n a w = 0 := by
    intro w hw
    by_contra hne
    exact h0 ⟨w, Finset.mem_erase.mpr ⟨hw, Finsupp.mem_support_iff.mpr hne⟩⟩
  by_cases hn : val R n a [] = 0
  · apply ha
    apply val_inj
    ext w
    by_cases hw : w = []
    · simp [hw, hn]
    · simp [h _ hw]
  · apply haz
    apply val_inj
    ext w
    by_cases hw : w = []
    · simp [hw, F_binary _ hn, atom]
    · simp [atom, h _ hw, hw]

def High (i : A.I) (w : List A.I) : Prop := ∀ j ∈ w, i < j

lemma high_mul (i : A.I) (a b : N R n) (ha : Supported (High i) (val R n a))
    (hb : Supported (High i) (val R n b)) : Supported (High i) (val R n (a*b)) := by
  rw [val_star]
  refine (ha.add hb).add (supported_prod R n ha hb (by simp [High]) ?_)
  intro u v hu hv _ j hj
  rcases List.mem_append.mp hj with jl | jr
  · exact hu j jl
  · exact hv j jr

def H (i : A.I) : Subgroup (N R n) where
  carrier := {a | Supported (High i) (val R n a) ∧ Supported (High i) (val R n a⁻¹)}
  one_mem' := by simp [supported_zero]
  mul_mem' := by
    intro a b ha hb
    exact ⟨high_mul R n i a b ha.1 hb.1, by
      rw [mul_inv_rev]
      exact high_mul R n i _ _ hb.2 ha.2⟩
  inv_mem' := by
    intro a ha
    exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

lemma above (i : A.I) (a : N R n) (ha : a ∈ H R n i) (w : List A.I) (hw : w ∈ view R n a) :
    ∀ j ∈ w, i < j := ha.1 w (Finset.mem_erase.mp hw).2

lemma xin (i j : A.I) (hij : i < j) : x R n j ∈ H R n i := by
  change Supported (High i) (val R n (x R n j)) ∧ Supported (High i) (val R n (x R n j)⁻¹)
  simp [Supported, atom, High, hij]

lemma prod_view (a b : N R n) :
    prod R n (val R n a) (val R n b) =
      ∑ u ∈ view R n a, ∑ v ∈ view R n b, elt (R.red n (u ++ v)) := by
  rw [prod_sum]
  calc
    _ = ∑ u ∈ view R n a, ∑ v ∈ view R n b, elt (pair R n u v) := by
      symm
      unfold view
      rw [Finset.sum_erase _ (by simp)]
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_erase _ (by simp)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      simp [pair, (live R n a u hu).1, (live R n b v hv).1]

@[simp] lemma view_x (i : A.I) : view R n (x R n i) = {[i]} := by
  simp [view, atom]

lemma commute (i : A.I) (a : N R n)
    (h : ∀ w ∈ view R n a, ∀ j ∈ w, A.c j i = none) :
    x R n i * a = a * x R n i := by
  have hs (w) (hw : w ∈ view R n a) := R.star n i w (live R n a w hw).1 (h w hw)
  apply val_inj
  rw [val_star, val_star, prod_view, prod_view, view_x, Finset.sum_singleton]
  simp only [Finset.sum_singleton]
  rw [Finset.sum_eq_zero (s := view R n a) (fun w hw => by rw [(hs w hw).1]; rfl)]
  rw [Finset.sum_eq_zero (s := view R n a) (fun w hw => by rw [(hs w hw).2]; rfl)]
  rw [add_comm (val R n (x R n i))]

lemma detect (a b : N R n) (u v : List A.I) (hu : u ∈ view R n a) (hv : v ∈ view R n b)
    (h : ∀ w ∈ view R n a, ∀ r ∈ view R n b, R.red n (w ++ r) =
      (if w = u ∧ r = v then some [] else none) ∧ R.red n (r ++ w) = none) :
    a * b = z R n * (b * a) := by
  have hf : prod R n (val R n a) (val R n b) = atom [] := by
    rw [prod_view, Finset.sum_eq_single_of_mem u hu]
    · rw [Finset.sum_eq_single_of_mem v hv]
      · simp [(h u hu v hv).1]
      · intro r hr hrv
        simp [(h u hu r hr).1, hrv]
    · intro w hw hwu
      exact Finset.sum_eq_zero fun r hr => by simp [(h w hw r hr).1, hwu]
  have hb : prod R n (val R n b) (val R n a) = 0 := by
    rw [prod_view]
    exact Finset.sum_eq_zero fun r hr =>
      Finset.sum_eq_zero fun w hw => by simp [(h w hw r hr).2]
  apply val_inj
  rw [val_star, val_star, val_z, prod_nil_left, val_star, hf, hb, add_zero, add_zero]
  ac_rfl

end ProdMin.WordAlg

namespace ProdMin
open WordAlg

/-- The discrete algebraic groups and all support and multiplication tests. -/
def groups (A : Alphabet) (R : Reduction A) : Groups A R where
  N := WordAlg.N R
  grp := fun _ => inferInstance
  h := WordAlg.h R
  z := WordAlg.z R
  nz := WordAlg.nz R
  hz := WordAlg.hz R
  x := WordAlg.x R
  xne := WordAlg.xne R
  bond := WordAlg.bond R
  view := WordAlg.view R
  live := WordAlg.live R
  nonempty := WordAlg.nonempty R
  H := WordAlg.H R
  above := WordAlg.above R
  xin := WordAlg.xin R
  commute := WordAlg.commute R
  detect := WordAlg.detect R

end ProdMin
