import K2180.InflationCocycle
import K2180.InflationReal

/-! A countable invariant set containing stationary boundary samples.
Only samples dense among the boundary points are needed, with endpoints
already present when testing gaps in the sampled chain. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Sheets Set Topology Filter
open scoped Classical
variable {G : Subgroup Perm}

def Boundary (g : G) (x : ℝ) := g.val x = x ∧ ¬ LocalId g x

structure Cloud (G : Subgroup Perm) where
  E : Set ℝ
  ct : Countable E
  hits : Hits (fun x : E => x.val)
  stable : ∀ (g : G) {x}, x ∈ E → g.val x ∈ E
  samples : ∀ (g : G) {x a b : ℝ}, a < x → x < b → Boundary g x →
    ∃ y ∈ E, a < y ∧ y < b ∧ Boundary g y

attribute [instance] Cloud.ct

namespace Cloud

def pick (g : G) (a b : ℚ) : ℝ :=
  if h : ∃ x : ℝ, ↑a < x ∧ x < ↑b ∧ Boundary g x then h.choose else 0

theorem pick_mem {g : G} {a b : ℚ} {x : ℝ}
    (ha : ↑a < x) (hb : x < ↑b) (hx : Boundary g x) :
    ↑a < pick g a b ∧ pick g a b < ↑b ∧ Boundary g (pick g a b) := by
  have h : ∃ x : ℝ, ↑a < x ∧ x < ↑b ∧ Boundary g x := ⟨x,ha,hb,hx⟩
  rw [pick,dite_eq_left h]
  exact h.choose_spec

theorem exists_cloud (G : Subgroup Perm) [Countable G] (S : Set ℝ) (hS : S.Countable) :
    ∃ A : Cloud G, S ⊆ A.E := by
  let J : Set ℝ := S ∪ range ((↑) : ℚ → ℝ) ∪ range (fun t : G × ℚ × ℚ => pick t.1 t.2.1 t.2.2)
  have hJ : J.Countable := (hS.union (countable_range _)).union (countable_range _)
  letI : Countable J := hJ.to_subtype
  let E := range (fun t : G × J => t.1.val t.2.val)
  have inside (x : ℝ) (hx : x ∈ J) : x ∈ E := ⟨(1,⟨x,hx⟩),rfl⟩
  refine ⟨⟨E,(countable_range _).to_subtype,?_,?_,?_⟩, fun x hx =>
    inside x (.inl (.inl hx))⟩
  · intro a b hab
    obtain ⟨x,hx⟩ := rat_hits a b hab
    exact ⟨⟨_,inside _ (.inl (.inr ⟨x,rfl⟩))⟩,hx⟩
  · rintro g _ ⟨⟨h,x⟩,rfl⟩
    exact ⟨(g*h,x),rfl⟩
  · intro g x a b ha hb hx
    obtain ⟨r,lr,ur⟩ := exists_rat_btwn ha
    obtain ⟨t,lt,ut⟩ := exists_rat_btwn hb
    obtain ⟨l,u,h⟩ := pick_mem ur lt hx
    exact ⟨_,inside _ (.inr ⟨(g,r,t),rfl⟩),lr.trans l,u.trans ut,h⟩

theorem within (A : Cloud G) {a b x : ℝ} (ha : a ∈ A.E) (hb : b ∈ A.E)
    (hx : x ∈ Icc a b) {g : G} (h : Boundary g x) :
    ∃ y ∈ A.E, y ∈ Icc a b ∧ Boundary g y := by
  rcases hx.1.eq_or_lt with k | l
  · exact ⟨x,k ▸ ha,hx,h⟩
  rcases hx.2.eq_or_lt with k | u
  · exact ⟨x,k.symm ▸ hb,hx,h⟩
  obtain ⟨y,hy,ly,uy,by'⟩ := A.samples g l u h
  exact ⟨y,hy,⟨ly.le,uy.le⟩,by'⟩

end Cloud

theorem boundary_between (s : SignedGroup G) {g : G} {a b : ℝ}
    (hf : ∃ z ∈ Icc a b, g.val z = z) (hm : ∃ w ∈ Icc a b, g.val w ≠ w) :
    ∃ x ∈ Icc a b, Boundary g x := by
  by_contra! bad
  let T := {x : ℝ | g.val x = x}
  have hc : IsClosed T := isClosed_eq (Signed.cont (s g)) continuous_id
  have hi (x : ℝ) (hx : x ∈ Icc a b) (ht : x ∈ T) : x ∈ interior T := by
    rw [mem_interior_iff_mem_nhds]
    exact show LocalId g x from by_contra fun k => bad _ hx ⟨ht,k⟩
  obtain ⟨z,hz,kz⟩ := hf
  obtain ⟨w,hw,kw⟩ := hm
  have cover : Icc a b ⊆ interior T ∪ Tᶜ := by
    intro x hx
    by_cases ht : x ∈ T
    · exact .inl (hi x hx ht)
    · exact .inr ht
  obtain ⟨x,_,ix,nx⟩ := isPreconnected_Icc (a := a) (b := b)
    (interior T) (Tᶜ) isOpen_interior hc.isOpen_compl cover
    ⟨z,hz,hi z hz kz⟩ ⟨w,hw,kw⟩
  exact nx (interior_subset ix)

theorem fixed_between {g : G} (hg : pos g) {a b : ℝ}
    (h : ∀ n : ℤ, (g ^ n).val a ≤ b) : ∃ x ∈ Icc a b, g.val x = x := by
  let S := range (fun n : ℤ => (g ^ n).val a)
  let e : ℝ ≃o ℝ := { toEquiv := g.val, map_rel_iff' := hg.le_iff_le }
  have hn : S.Nonempty := range_nonempty _
  have hb : b ∈ upperBounds S := by rintro _ ⟨n,rfl⟩; exact h n
  have hs : IsLUB S (sSup S) := isLUB_csSup hn ⟨b,hb⟩
  refine ⟨sSup S,⟨hs.1 (show a ∈ S from ⟨0,by dsimp; rw [zpow_zero]; rfl⟩),hs.2 hb⟩,?_⟩
  have he : e '' S = S := by
    ext x; constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      refine ⟨1+n,?_⟩
      change (g^(1+n)).val a = g.val ((g^n).val a)
      rw [zpow_add,zpow_one,mul_val]
    · rintro ⟨n,rfl⟩
      refine ⟨(g^(n-1)).val a,⟨n-1,rfl⟩,?_⟩
      change g.val ((g^(n-1)).val a) = _
      have e' : g * g ^ (n-1) = g^n := by
        calc
          _ = g ^ (1:ℤ) * g ^ (n-1) := by rw [zpow_one]
          _ = _ := by rw [← zpow_add,show 1+(n-1) = n by omega]
      rw [← mul_val,e']
  have h' : IsLUB (e '' S) (e (sSup S)) := e.isLUB_image.mpr (by rw [e.symm_apply_apply]; exact hs)
  rw [he] at h'
  exact h'.unique hs

theorem Cloud.gap (A : Cloud G) (s : SignedGroup G) {g : G} (hg : pos g)
    {a b : ℝ} (ha : a ∈ A.E) (hb : b ∈ A.E)
    (h : ∀ n : ℤ, (g ^ n).val a ≤ b) (m : ∃ w ∈ Icc a b, g.val w ≠ w) :
    ∃ z ∈ A.E, z ∈ Icc a b ∧ Boundary g z := by
  obtain ⟨x,hx,bx⟩ := boundary_between s (fixed_between hg h) m
  exact A.within ha hb hx bx

#print axioms Cloud.gap
#print axioms Cloud.exists_cloud
end K2180.Inflation
