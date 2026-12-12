import K2180.Fundamental

/-! Conjugacy for a countable chain with three densely occurring colors. -/
namespace K2180.Inflation
open Set
noncomputable section
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
variable {f : X ≃o X} {g : Y ≃o Y} {x : X} {y : Y}

namespace Blocks

def run (f : X ≃o X) (x : X) : block f x ≃o block f x where
  toFun u := ⟨f u.val,Same.trans u.property (by simpa using Same.power f u.val 1)⟩
  invFun v := ⟨f.symm v.val,Same.trans v.property (by have t := Same.power f v.val (-1); rw [zpow_neg_one] at t; exact t)⟩
  left_inv u := Subtype.ext (f.symm_apply_apply _)
  right_inv v := Subtype.ext (f.apply_symm_apply _)
  map_rel_iff' := f.le_iff_le

def seed (f : X ≃o X) (x : X) : block f x := ⟨x,Same.refl _ _⟩

lemma run_pow (x : X) (z : block f x) (n : ℤ) :
    ((run f x ^ n) z).val = (f^n) z.val := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm,step,step,zpow_one,zpow_one]
    exact congrArg f ih
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm,step,step,zpow_neg_one,zpow_neg_one]
    exact congrArg f.symm ih

lemma full_block (h : f x ≠ x) (z : block f x) : Span (run f x) (seed f x) z := by
  rcases (show Same f x z.val from z.property) with ⟨⟨m,a⟩,⟨n,b⟩⟩|k
  · refine ⟨⟨m,?_⟩,⟨n,?_⟩⟩
    · change ((run f x ^ m) (seed f x)).val ≤ z.val
      rw [run_pow]; exact a
    · change z.val ≤ ((run f x ^ n) (seed f x)).val
      rw [run_pow]; exact b
  exact (h k.left).elim

lemma inverse_span {y : X} (h : Span f x y) : Span f⁻¹ x y := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  exact ⟨⟨-m,by simpa only [inv_zpow,zpow_neg,inv_inv] using a⟩,
    ⟨-n,by simpa only [inv_zpow,zpow_neg,inv_inv] using b⟩⟩

instance dense [DenselyOrdered X] : DenselyOrdered (block f x) := by
  constructor
  intro a b h
  obtain ⟨z,u,v⟩ := exists_between (show a.val < b.val from h)
  have t : Same f x a.val := a.property
  exact ⟨⟨z,t.trans ((t.symm.trans b.property).convex u.le v.le)⟩,u,v⟩

lemma fixed_all (h : f x = x) (z : block f x) : run f x z = z := by
  apply Subtype.ext
  change f z.val = z.val
  rcases (show Same f x z.val from z.property) with t|t
  · rwa [← t.fixed h]
  exact t.right

lemma interior [DenselyOrdered X] (hf : Vivid f) (h : f x = x) (z : block f x) :
    ∃ a b : block f x, a < z ∧ z < b := by
  have hz : f z.val = z.val := congrArg Subtype.val (fixed_all h z)
  obtain ⟨a,b,l,r,hz'⟩ := hf.solid z.val hz
  obtain ⟨u,hu,lu⟩ := exists_between l
  obtain ⟨v,hv,rv⟩ := exists_between r
  have h₀ : Same f x z.val := z.property
  have h₁ : Same f z.val u := by
    right
    intro w hw
    rw [uIcc_of_ge lu.le] at hw
    exact hz' _ ⟨hu.trans_le hw.1,hw.2.trans_lt r⟩
  have h₂ : Same f z.val v := by
    right
    intro w hw
    rw [uIcc_of_le hv.le] at hw
    exact hz' _ ⟨l.trans_le hw.1,hw.2.trans_lt rv⟩
  exact ⟨⟨u,h₀.trans h₁⟩,⟨v,h₀.trans h₂⟩,lu,hv⟩

lemma ends [DenselyOrdered X] (hf : Vivid f) (h : f x = x) :
    NoMinOrder (block f x) ∧ NoMaxOrder (block f x) := by
  constructor
  · constructor
    intro z
    obtain ⟨u,_,a,_⟩ := interior hf h z
    exact ⟨u,a⟩
  · constructor
    intro z
    obtain ⟨_,v,_,b⟩ := interior hf h z
    exact ⟨v,b⟩

variable [Countable X] [Countable Y] [DenselyOrdered X] [DenselyOrdered Y]

theorem match_block (hf : Vivid f) (hg : Vivid g) (e : paint f x = paint g y) :
    ∃ E : block f x ≃o block g y, ∀ u, E (run f x u) = run g y (E u) := by
  unfold paint at e
  rcases lt_trichotomy (f x) x with h|h|h
  · have k : g y < y := (lt_iff_lt_of_cmp_eq_cmp e).mp h
    have a : seed f x < (run f x)⁻¹ (seed f x) := f.lt_symm_apply.mpr h
    have b : seed g y < (run g y)⁻¹ (seed g y) := g.lt_symm_apply.mpr k
    obtain ⟨E,H⟩ := move_up a b (fun z => inverse_span (full_block h.ne z))
      (fun z => inverse_span (full_block k.ne z))
    refine ⟨E,fun u => ?_⟩
    have eq := H (run f x u)
    change E ((run f x).symm _) = (run g y).symm _ at eq
    rw [OrderIso.symm_apply_apply] at eq
    simpa only [OrderIso.apply_symm_apply] using (congrArg (run g y) eq).symm
  · have k : g y = y := by rw [← cmp_eq_eq_iff,← e,cmp_eq_eq_iff]; exact h
    obtain ⟨l₁,r₁⟩ := ends hf h
    obtain ⟨l₂,r₂⟩ := ends hg k
    haveI : Nonempty (block f x) := ⟨seed _ _⟩
    haveI : Nonempty (block g y) := ⟨seed _ _⟩
    obtain ⟨E⟩ := Order.iso_of_countable_dense (α := block f x) (β := block g y)
    exact ⟨E,fun u => by rw [fixed_all h,fixed_all k]⟩
  · have k : y < g y := by rw [← cmp_eq_gt_iff,← e,cmp_eq_gt_iff]; exact h
    exact move_up (show seed f x < run f x (seed f x) from h)
      (show seed g y < run g y (seed g y) from k) (full_block h.ne') (full_block k.ne')

end Blocks

open Blocks
variable [Countable X] [Countable Y] [DenselyOrdered X] [DenselyOrdered Y]
  [NoMinOrder X] [NoMaxOrder X] [NoMinOrder Y] [NoMaxOrder Y] [Nonempty X] [Nonempty Y]

theorem conjugacy (hf : Vivid f) (hg : Vivid g) :
    ∃ e : X ≃o Y, ∀ x, e (f x) = g (e x) := by
  haveI : Nonempty (Index f) := ⟨idx f (Classical.arbitrary _)⟩
  haveI : Nonempty (Index g) := ⟨idx g (Classical.arbitrary _)⟩
  obtain ⟨e,he⟩ := Colored.iso (Blocks.rich hf) (Blocks.rich hg)
  choose E H using fun i : Index f => match_block hf hg (x := i.val) (y := (e i).val) (he i)
  let F (a : X) := (E (idx f a) ⟨a,(rep_eq f a).symm⟩).val
  have mem (i : Index f) (u : block f i.val) : idx f u.val = i :=
    ((idx_same f _ _).mpr (Same.symm u.property)).trans (idx_val i)
  have formula (i : Index f) (u : block f i.val) : F u.val = (E i u).val := by
    have pr (a : X) (j : Index f) (hj : idx f a = j) (h : Same f j.val a) :
        F a = (E j ⟨a,h⟩).val := by
      subst j
      rfl
    exact pr _ _ (mem i u) u.property
  have mono : StrictMono F := by
    intro a b hab
    rcases (idx_mono f hab.le).eq_or_lt with h|h
    · let u : block f (idx f b).val := ⟨a,by rw [← h]; exact (rep_eq f a).symm⟩
      let v : block f (idx f b).val := ⟨b,(rep_eq f b).symm⟩
      have k : (E (idx f b) u).val < (E (idx f b) v).val :=
        (E (idx f b)).strictMono (show u < v from hab)
      exact (formula _ u).trans_lt (k.trans_eq (formula _ v).symm)
    have t := e.strictMono h
    have hn : ¬ Same g (e (idx f a)).val (e (idx f b)).val := by
      rw [← idx_same,idx_val,idx_val]; exact t.ne
    exact ordered (show (e (idx f a)).val < (e (idx f b)).val from t) hn
      (E (idx f a) ⟨a,(rep_eq f a).symm⟩).property
      (E (idx f b) ⟨b,(rep_eq f b).symm⟩).property
  have onto : Function.Surjective F := by
    intro b
    obtain ⟨i,hi⟩ := e.surjective (idx g b)
    let v : block g (e i).val := ⟨b,by rw [hi]; exact (rep_eq g b).symm⟩
    obtain ⟨u,hu⟩ := (E i).surjective v
    exact ⟨u.val,(formula i u).trans (congrArg Subtype.val hu)⟩
  refine ⟨StrictMono.orderIsoOfSurjective F mono onto,?_⟩
  intro a
  let i := idx f a
  let u : block f i.val := ⟨a,(rep_eq f a).symm⟩
  exact (formula i (run f _ u)).trans (congrArg Subtype.val (H i u))

#print axioms conjugacy
end
end K2180.Inflation
