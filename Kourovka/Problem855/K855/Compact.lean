import K855.Base

/-! Closure of extensions under approximation by finite multiplication tables. -/
noncomputable section
namespace K855
universe u
open Filter
open scoped Classical

namespace Compact

variable {G : Type u} [Group G] {ι : Type u} {F : ι → Type u} [∀ i, Group (F i)]

omit [Group G] in
private lemma all_in_finset {L : Filter ι} {s : Finset G} {p : ι → G → Prop}
    (h : ∀ x, ∀ᶠ i in L, p i x) : ∀ᶠ i in L, ∀ x ∈ s, p i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    filter_upwards [h a, ih] with i ha hi x hx
    rcases Finset.mem_insert.mp hx with rfl | hs
    · exact ha
    · exact hi x hs

/-- A single index can enforce all products and distinctions of a finite table. -/
lemma of_eventual {A : QVar.{u}} (L : Filter ι) [NeBot L] (h : ∀ i, A (F i))
    (v : ∀ i, G → F i)
    (hm : ∀ x y, ∀ᶠ i in L, v i (x * y) = v i x * v i y)
    (hi : ∀ x y, ∀ᶠ i in L, v i x = v i y → x = y) : A G := by
  apply A.local_closed
  intro s
  have he : ∀ᶠ i in L, ∀ x ∈ s, ∀ y ∈ s,
      (v i x = v i y → x = y) ∧ v i (x * y) = v i x * v i y := by
    apply all_in_finset
    intro x
    apply all_in_finset
    intro y
    exact (hi x y).and (hm x y)
  obtain ⟨i, hi⟩ := he.exists
  exact ⟨F i, inferInstance, h i, v i, fun x hx y hy => (hi x hx y hy).1,
    fun x hx y hy _ => (hi x hx y hy).2⟩

/-- Take the quotient by the elements eventually sent to one. On representatives
of distinct cosets the ultrafilter ensures eventual distinctness. -/
lemma can_test {A : QVar.{u}} (U : Ultrafilter ι) (h : ∀ i, A (F i))
    (v : ∀ i, G → F i)
    (hm : ∀ x y, ∀ᶠ i in (U : Filter ι), v i (x * y) = v i x * v i y) :
    ∃ (Y : Type u) (_ : Group Y) (p : G →* Y), A Y ∧
      ∀ x, x ∈ p.ker → ∀ᶠ i in (U : Filter ι), v i x = 1 := by
  let L : Filter ι := U
  have ho : ∀ᶠ i in L, v i 1 = 1 := by
    filter_upwards [hm 1 1] with i hi
    apply mul_left_cancel (a := v i 1)
    simpa only [one_mul, mul_one] using hi.symm
  have hinv (x : G) : ∀ᶠ i in L, v i x⁻¹ = (v i x)⁻¹ := by
    filter_upwards [hm x⁻¹ x, ho] with i hi h1
    calc
      v i x⁻¹ = v i x⁻¹ * v i x * (v i x)⁻¹ := by group
      _ = (v i x)⁻¹ := by rw [← hi, inv_mul_cancel, h1, one_mul]
  let N : Subgroup G :=
    { carrier := { x : G | ∀ᶠ i in L, v i x = 1 }
      one_mem' := ho
      mul_mem' := by
        intro x y hx hy
        change ∀ᶠ i in L, v i x = 1 at hx
        change ∀ᶠ i in L, v i y = 1 at hy
        change ∀ᶠ i in L, v i (x*y) = 1
        filter_upwards [hx,hy,hm x y] with i hx' hy' hxy
        rw [hxy, hx', hy', one_mul]
      inv_mem' := by
        intro x hx
        change ∀ᶠ i in L, v i x = 1 at hx
        change ∀ᶠ i in L, v i x⁻¹ = 1
        filter_upwards [hx, hinv x] with i hx' hi
        rw [hi, hx', inv_one] }
  let : N.Normal :=
    ⟨by
      intro x hx g
      change ∀ᶠ i in L, v i x = 1 at hx
      change ∀ᶠ i in L, v i (g*x*g⁻¹) = 1
      filter_upwards [hx, hm g x, hm (g*x) g⁻¹, hinv g] with i hx' h₁ h₂ h₃
      rw [h₂, h₁, h₃, hx', mul_one, mul_inv_cancel]⟩
  let q := QuotientGroup.mk' N
  have heq (x y : G) : q x = q y ↔ ∀ᶠ i in L, v i x = v i y := by
    refine QuotientGroup.eq.trans ?_
    change (∀ᶠ i in L, v i (x⁻¹*y) = 1) ↔ _
    constructor
    · intro h'
      filter_upwards [h', hm x⁻¹ y, hinv x] with i hi hmul hi'
      apply inv_mul_eq_one.mp
      simpa only [hmul, hi'] using hi
    · intro h'
      filter_upwards [h', hm x⁻¹ y, hinv x] with i hi hmul hi'
      simp [hmul, hi', hi]
  refine ⟨G ⧸ N, inferInstance, q, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
    have hqr (x) : q (r x) = x := hr x
    apply of_eventual L h (fun i x => v i (r x))
    · intro x y
      have hep := (heq (r (x*y)) (r x * r y)).mp (by rw [map_mul, hqr, hqr, hqr])
      filter_upwards [hep, hm (r x) (r y)] with i hi hxy
      exact hi.trans hxy
    · intro x y
      by_cases hxy : x = y
      · exact Eventually.of_forall fun _ _ => hxy
      have hne : ¬ ∀ᶠ i in L, v i (r x) = v i (r y) := by
        intro ht
        exact hxy ((hqr x).symm.trans (((heq _ _).mpr ht).trans (hqr y)))
      have hne' : ∀ᶠ i in L, ¬ v i (r x) = v i (r y) := by
        exact U.eventually_not.mpr hne
      exact hne'.mono fun i hi hij => False.elim (hi hij)
  · intro x hx
    change x ∈ (QuotientGroup.mk' N).ker at hx
    rw [QuotientGroup.ker_mk'] at hx
    exact hx

end Compact

/-- Approximate each finite table in some extension and take an ultrafilter
refining the tails. The quotient comes from the projections. On its kernel
the original approximations eventually land in the given kernel groups. -/
theorem local_ext {A B : QVar.{u}} {G : Type u} [Group G] (h : Approx (Ext A B) G) :
    Ext A B G := by
  have witnesses (s : Finset G) :
      ∃ (H Y : Type u) (_ : Group H) (_ : Group Y) (p : H →* Y) (f : G → H),
        A p.ker ∧ B Y ∧ Fits s f := by
    obtain ⟨H, iH, ⟨Y, iY, p, hk, hY⟩, f, hf⟩ := h s
    exact ⟨H, Y, iH, iY, p, f, hk, hY, hf⟩
  choose H Y iH iY p f hf using witnesses
  let U := Ultrafilter.of (Filter.atTop : Filter (Finset G))
  let L : Filter (Finset G) := U
  have mem (x : G) : ∀ᶠ i in L, x ∈ i := by
    have hle : L ≤ atTop := Ultrafilter.of_le _
    exact ((eventually_ge_atTop ({x} : Finset G)).filter_mono hle).mono
      fun _ hi => hi (Finset.mem_singleton_self x)
  have hm (x y : G) : ∀ᶠ i in L, f i (x*y) = f i x * f i y := by
    filter_upwards [mem x, mem y, mem (x*y)] with i hx hy hxy
    exact (hf i).2.2.2 x hx y hy hxy
  have hpm (x y : G) : ∀ᶠ i in L, p i (f i (x*y)) = p i (f i x) * p i (f i y) := by
    filter_upwards [hm x y] with i hi
    rw [hi, map_mul]
  obtain ⟨Q, iQ, q, hQ, hk⟩ := Compact.can_test U (fun i => (hf i).2.1)
    (fun i x => p i (f i x)) hpm
  refine ⟨Q, iQ, q, ?_, hQ⟩
  let k (i : Finset G) (x : q.ker) : (p i).ker :=
    if h : f i x ∈ (p i).ker then ⟨f i x,h⟩ else 1
  have ke (x : q.ker) : ∀ᶠ i in L, (k i x : H i) = f i x := by
    filter_upwards [hk x x.property] with i hi
    simp [k, hi]
  apply Compact.of_eventual L (fun i => (hf i).1) k
  · intro x y
    filter_upwards [ke x, ke y, ke (x * y), hm x y] with i hx hy hxy hi
    apply Subtype.ext
    rw [Subgroup.coe_mul, hx, hy, hxy, Subgroup.coe_mul]
    exact hi
  · intro x y
    filter_upwards [ke x, ke y, mem x, mem y] with i hx hy ha hb
    intro eq
    apply Subtype.ext
    exact (hf i).2.2.1 ha hb (hx.symm.trans ((congrArg Subtype.val eq).trans hy))

end K855

