import K55.FactorBad
import K55.LaurentFields

/-! The center acts as a scalar on the chosen generators. Its fixed field
carries the two commuting scalar automorphisms. -/
set_option autoImplicit false
noncomputable section
namespace K55.Factor
open Laurent
variable {B K V : Type} [CommGroup B] [Field K] [AddCommGroup V] [Module K V]
  (D : Factor B K V)

def pair (x y : D.L) : Bool → RingAut K
  | false => D.σ x
  | true => D.σ y

abbrev centerField (z : D.L) := constants (fun _ : Unit => D.σ z)

lemma center_iff (z : D.L) (a : K) : a ∈ D.centerField z ↔ D.σ z a = a :=
  ⟨fun h => h (), fun h _ => h⟩

variable {m : ℕ} {x y z : D.L} (hx : x.val = Γ.X^m) (hy : y.val = Γ.Y^m)
    (hz : z.val = Γ.Z^(m*m))

include hx hy hz in
lemma swap_scalar (a : K) : D.σ y (D.σ x a) = D.σ z (D.σ x (D.σ y a)) := by
  have he : y * x = z * (x * y) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_mul,hx,hy,hz,swap]
  change (D.σ y * D.σ x) a = (D.σ z * (D.σ x * D.σ y)) a
  rw [← map_mul,← map_mul,← map_mul,he]

include hx hy hz in
lemma all_fixed (a : K) (ha : ∀ i, D.pair x y i a = a) : a ∈ D.centerField z := by
  have h := D.swap_scalar hx hy hz a
  have h₁ : D.σ x a = a := ha false
  have h₂ : D.σ y a = a := ha true
  rw [h₁,h₂,h₁] at h
  exact (D.center_iff _ _).mpr h.symm

include hz in
lemma comm_center {w : D.L} {a : H} (hw : w.val = (Γ.ι a)^m) :
    Commute (D.σ z) (D.σ w) := by
  apply Commute.map
  apply Subtype.ext
  change z.val * w.val = w.val * z.val
  rw [hz,hw]
  exact (((H.Z_commute a).map Γ.ι).pow_left _).pow_right _

include hx hy hz in
lemma center_stable (i : Bool) (a : K) :
    D.pair x y i a ∈ D.centerField z ↔ a ∈ D.centerField z := by
  have h : Commute (D.σ z) (D.pair x y i) := by
    cases i
    · exact D.comm_center hz (a := H.X) hx
    · exact D.comm_center hz (a := H.Y) hy
  have he : D.σ z (D.pair x y i a) = D.pair x y i (D.σ z a) :=
    DFunLike.congr_fun h.eq a
  rw [D.center_iff,D.center_iff,he,(D.pair x y i).injective.eq_iff]

def restrictPair (hx : x.val = Γ.X^m) (hy : y.val = Γ.Y^m)
    (hz : z.val = Γ.Z^(m*m)) (i : Bool) : RingAut (D.centerField z) :=
  restrictAut _ _ (D.center_stable hx hy hz i)

include hx hy hz in
lemma commute_pair (a : D.centerField z) :
    D.restrictPair hx hy hz true (D.restrictPair hx hy hz false a) =
      D.restrictPair hx hy hz false (D.restrictPair hx hy hz true a) := by
  apply Subtype.ext
  change D.σ y (D.σ x a.val) = D.σ x (D.σ y a.val)
  rw [D.swap_scalar hx hy hz]
  exact (D.center_iff _ _).mp
    (D.restrictPair hx hy hz false (D.restrictPair hx hy hz true a)).property

end K55.Factor


