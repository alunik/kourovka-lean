import K2180.InflationChain

/-! Each half over a stationary point has an invariant convex copy of
the rational chain. Over boundary points it has all three colors. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Sheets Set
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

theorem advance (f : X ≃o X) (m n : ℤ) (x : X) : (f ^ (m+n)) x = (f ^ m) ((f ^ n) x) := by
  rw [zpow_add]; rfl

theorem follow {f : X ≃o X} {g : Y ≃o Y} {i : X → Y} (h : ∀ t, g (i t) = i (f t))
    (n : ℤ) (t : X) : (g ^ n) (i t) = i ((f ^ n) t) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero]; rfl
  | succ k ih => rw [add_comm,advance,advance,zpow_one,zpow_one,ih,h]
  | pred k ih =>
    rw [sub_eq_add_neg,add_comm,advance,advance,zpow_neg_one,zpow_neg_one,ih]
    apply g.injective
    rw [h]
    exact (g.apply_symm_apply _).trans (congrArg i (f.apply_symm_apply _)).symm

namespace Mirror
def inv (f : ℚ ≃o ℚ) : ℚ ≃o ℚ where
  toFun t := -f (-t)
  invFun t := -f.symm (-t)
  left_inv := fun x => by simp
  right_inv := fun x => by simp
  map_rel_iff' := by intro a b; simp

theorem inv_apply (f : ℚ ≃o ℚ) (t : ℚ) : inv f t = -f (-t) := rfl

theorem inv_pow (f : ℚ ≃o ℚ) (n : ℤ) (t : ℚ) : (inv f ^ n) t = -((f ^ n) (-t)) :=
  ((congrArg (inv f ^ n) (neg_neg t)).symm).trans
    (follow (f := f) (g := inv f) (i := fun t => -t) (fun z => by simp [inv_apply]) n (-t))

theorem color {f : ℚ ≃o ℚ} {t : ℚ} {c : Ordering} (h : cmp (f t) t = c.swap) :
    cmp (inv f (-t)) (-t) = c := by
  rw [inv_apply,neg_neg]
  cases c
  · exact (cmp_eq_lt_iff _ _).mpr (neg_lt_neg ((cmp_eq_gt_iff _ _).mp h))
  · exact (cmp_eq_eq_iff _ _).mpr (congrArg Neg.neg ((cmp_eq_eq_iff _ _).mp h))
  · exact (cmp_eq_gt_iff _ _).mpr (neg_lt_neg ((cmp_eq_lt_iff _ _).mp h))

theorem vivid {f : ℚ ≃o ℚ} (m : Vivid f) : Vivid (inv f) := by
  constructor
  · intro t c
    obtain ⟨⟨x,l,hx⟩,⟨y,r,hy⟩⟩ := m.sides (-t) c.swap
    exact ⟨⟨-y,by linarith,color hy⟩,⟨-x,by linarith,color hx⟩⟩
  · intro a b h k c
    obtain ⟨w,⟨u,v⟩,hw⟩ := k
    have hl (n : ℤ) : (f ^ n) (-b) < -a := by
      have t := h (-n)
      rw [inv_pow,zpow_neg] at t
      apply (f ^ n).lt_symm_apply.mp
      change -b < (f ^ n)⁻¹ (-a)
      linarith
    have hm : f (-w) ≠ -w := fun e => hw (by rw [inv_apply,e,neg_neg])
    obtain ⟨x,l,r,hx⟩ := m.mixed _ _ hl ⟨-w,⟨neg_le_neg v,neg_le_neg u⟩,hm⟩ c.swap
    exact ⟨-x,by linarith,by linarith,color hx⟩
  · intro t ht
    rw [inv_apply] at ht
    obtain ⟨a,b,l,r,e⟩ := m.solid (-t) (by linarith)
    refine ⟨-b,-a,by linarith,by linarith,?_⟩
    rintro x ⟨hx,hy⟩
    rw [inv_apply,e (-x) ⟨by linarith,by linarith⟩,neg_neg]

end Mirror

namespace Cloud
variable {G : Subgroup Perm} (A : Cloud G) (C : Cocycle G) (s : SignedGroup G)
variable {g : G} (hg : pos g)

def half (x : A.E) (b : Bool) : ℚ ≃o ℚ :=
  if b then Mirror.inv (C.u g (x.val,b)) else C.u g (x.val,b)

theorem half_apply {x : A.E} (hx : g.val x.val = x.val) (b : Bool) (t : ℚ) :
    A.inc C s hg (A.pt x b t) = A.pt x b (A.half C (g := g) x b t) := by
  have e : A.transport g x = x := Subtype.ext hx
  rw [inc_send,send_pt,e,rev_pos hg]
  unfold Cocycle.step move half
  rw [rev_pos hg]
  cases b <;> rfl

include hg in
theorem half_vivid (hC : C.Full) {x : A.E} (hx : Boundary g x.val) (b : Bool) :
    Vivid (A.half C (g := g) x b) := by
  have he : move g (x.val,b) = (x.val,b) := by
    unfold move; rw [rev_pos hg,hx.1]; cases b <;> rfl
  have hv := hC g _ he hx.2
  cases b
  · exact hv
  · exact Mirror.vivid hv

theorem half_convex {x : A.E} {b : Bool} {t u : ℚ} {z : A.Spot}
    (h : z ∈ Icc (A.pt x b t) (A.pt x b u)) :
    ∃ r ∈ Icc t u, z = A.pt x b r := by
  obtain ⟨y,a,r,rfl⟩ := A.decom z
  have e : x = y := Subtype.ext (le_antisymm (A.down_mono h.1) (A.down_mono h.2))
  subst y
  have l : b ≤ a := Prod.Lex.monotone_fst (toLex (b,t)) (toLex (a,r))
    (by simpa [pt,Prod.Lex.toLex_le_toLex] using h.1)
  have k : a ≤ b := Prod.Lex.monotone_fst (toLex (a,r)) (toLex (b,u))
    (by simpa [pt,Prod.Lex.toLex_le_toLex] using h.2)
  have e' := le_antisymm l k
  subst a
  exact ⟨r,⟨(A.strict x b).le_iff_le.mp h.1,(A.strict x b).le_iff_le.mp h.2⟩,rfl⟩

theorem half_color {x : A.E} (hx : g.val x.val = x.val) (b : Bool) (t : ℚ) :
    cmp (A.inc C s hg (A.pt x b t)) (A.pt x b t) =
      cmp (A.half C (g := g) x b t) t := by
  rw [A.half_apply C s hg hx]
  exact cmp_mono (A.strict _ _) _ _

theorem half_sides (hC : C.Full) {x : A.E} (hx : Boundary g x.val) (b : Bool)
    (t : ℚ) (c : Ordering) :
    (∃ r < t, cmp (A.inc C s hg (A.pt x b r)) (A.pt x b r) = c) ∧
    (∃ r > t, cmp (A.inc C s hg (A.pt x b r)) (A.pt x b r) = c) := by
  simp only [A.half_color C s hg hx.1]
  exact (A.half_vivid C hg hC hx b).sides t c

theorem half_solid (hC : C.Full) {x : A.E} (hx : g.val x.val = x.val) (b : Bool)
    {t : ℚ} (h : A.inc C s hg (A.pt x b t) = A.pt x b t) :
    ∃ a d, a < A.pt x b t ∧ A.pt x b t < d ∧
        ∀ z ∈ Ioo a d, A.inc C s hg z = z := by
  by_cases idg : LocalId g x.val
  · obtain ⟨r,hr⟩ := exists_lt t
    obtain ⟨u,hu⟩ := exists_gt t
    refine ⟨A.pt x b r,A.pt x b u,A.strict x b hr,A.strict x b hu,?_⟩
    intro z hz
    obtain ⟨v,_,rfl⟩ := A.half_convex (Ioo_subset_Icc_self hz)
    exact A.send_local C s idg
  · rw [A.half_apply C s hg hx] at h
    have hv := A.half_vivid C hg hC (x := x) ⟨hx,idg⟩ b
    obtain ⟨r,u,lr,lu,k⟩ := hv.solid _ ((A.strict _ _).injective h)
    refine ⟨A.pt x b r,A.pt x b u,A.strict x b lr,A.strict x b lu,?_⟩
    intro z hz
    obtain ⟨v,_,rfl⟩ := A.half_convex (Ioo_subset_Icc_self hz)
    rw [A.half_apply C s hg hx,k v ⟨(A.strict x b).lt_iff_lt.mp hz.1,
      (A.strict x b).lt_iff_lt.mp hz.2⟩]

theorem half_mixed (hC : C.Full) {x : A.E} (hx : g.val x.val = x.val)
    (b : Bool) {t u : ℚ}
    (h : ∀ n : ℤ, (A.inc C s hg ^ n) (A.pt x b t) < A.pt x b u)
    (m : ∃ w ∈ Icc (A.pt x b t) (A.pt x b u), A.inc C s hg w ≠ w)
    (c : Ordering) :
    ∃ z, A.pt x b t < z ∧ z < A.pt x b u ∧ cmp (A.inc C s hg z) z = c := by
  obtain ⟨w,hw,hw'⟩ := m
  obtain ⟨r,hr,rfl⟩ := A.half_convex hw
  have e := A.half_apply C s hg hx b
  have hb : Boundary g x.val := ⟨hx,fun hh => hw' (A.send_local C s hh)⟩
  have hv := A.half_vivid C hg hC hb b
  have a (n : ℤ) : (A.half C (g := g) x b ^ n) t < u := by
    apply (A.strict x b).lt_iff_lt.mp
    rw [← follow e]
    exact h n
  have k : A.half C (g := g) x b r ≠ r := fun q => hw' (by rw [e,q])
  obtain ⟨z,l,d,hz⟩ := hv.mixed _ _ a ⟨r,hr,k⟩ c
  exact ⟨A.pt x b z,A.strict x b l,A.strict x b d,(A.half_color C s hg hx b z).trans hz⟩

end Cloud
#print axioms Cloud.half_mixed
#print axioms Cloud.half_solid
end K2180.Inflation
