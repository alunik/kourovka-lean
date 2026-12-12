import K1252.Descent
import K1252.HollandDensity
import K1252.Signs
import K1252.PathMap

/-! An orbit at the boundary, with its two limiting cones. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace K1252.Path
open Set K1252.Fiber
variable {κ : Type} {d : κ → ℝ → ℝ} {L : ℕ} {P : PointTest κ}

theorem two_of_ncard {α : Type} {s : Set α} (hs : s.Finite) (hn : s.ncard ≤ 2) :
    AtMostTwo (↥s) := by
  intro a b c ab ac
  by_contra bc
  have ha : a.val ∉ ({b.val,c.val} : Set α) := by
    simp only [mem_insert_iff, mem_singleton_iff]
    exact fun e => e.elim (fun h => ab (Subtype.ext h)) (fun h => ac (Subtype.ext h))
  have hsub : ({a.val,b.val,c.val} : Set α) ⊆ s := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact a.property
    · exact b.property
    · exact c.property
  have h3 := (ncard_le_ncard hsub hs).trans hn
  rw [ncard_insert_of_notMem ha, ncard_pair (fun h => bc (Subtype.ext h))] at h3
  contradiction

theorem path_dense [Finite κ] (hd : ∀ i, Controlled (d i)) (hg : Generic d)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : Dense {x | FreePoint (path hd t) x} :=
  hg.dense_free_points ht.1.ne' (path_action hd t)
    (path_letter hd ⟨ht.1.le,ht.2⟩) (path_analytic hd t)

theorem path_germs (hd : ∀ i, Controlled (d i)) (hg : Generic d)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : regularGerms (path hd t) :=
  analytic_germs (path_action hd t) (path_analytic hd t)
    (hg.faithful ht.1.ne' (path_action hd t) (path_letter hd ⟨ht.1.le,ht.2⟩))

def Collision (P : PointTest κ) (L : ℕ) : Prop :=
  ∃ (D : Type) (_ : LinearOrder D) (Y : κ → Perm D) (p : D),
    Function.Surjective (walk Y p) ∧ (∀ v, ∃ i, act v (Y i) ≠ v) ∧
    (∀ U : Tree Y p, AtMostTwo U.Basis) ∧
    ∃ (a b : FreeGroup κ → Bool), Positive a ∧ Positive b ∧
      (∀ w, p < walk Y p w → a w = true) ∧ (∀ w, p < walk Y p w → b w = true) ∧
      a ∈ failures L P ∧ (∀ w, shift w b ∉ failures L P) ∧
      ∀ w, walk Y p w = p → shift w b = b

theorem collision [Finite κ] (hd : ∀ i, Controlled (d i)) (hg : Generic d)
    (hne : (failed (tagged (path hd)) (failures L P)).Nonempty)
    {δ M : ℝ} (hp : 0 < δ)
    (hb : ∀ q ∈ failed (tagged (path hd)) (failures L P),
       δ ≤ q.1.1 ∧ q.1.2 ∈ Icc (-M) M) : Collision P L := by
  obtain ⟨t,p,a,b,ht,pa,pb,ra,rb,fa,gb,inv⟩ := crossing (path_action hd) (path_joint hd)
    (path_dense hd hg) (path_germs hd hg) (failures_clopen L P) hne hp hb
  let X := (path_action hd t).letters
  let Y := Holland.letters X p
  let v := Holland.origin X p
  have he := path_letter hd (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
  have hv (w : FreeGroup κ) : (walk Y v w).val = path hd t w p :=
    (Holland.orbit_walk X p v w).trans ((path_action hd t).walk_letters p w)
  refine ⟨Holland.Orbit X p, inferInstance,Y,v,Holland.orbit_surjective X p,?_,?_,
    a,b,pa,pb,?_,?_,fa,gb,?_⟩
  · intro u
    by_contra! h
    apply hg.not_common ht.1.ne' u.val
    intro i
    exact (he i u.val).symm.trans ((Holland.orbit_step X p u i).symm.trans
      (congrArg Subtype.val (h i)))
  · intro U
    have hedge (e : Holland.Orbit X p × κ) :
        e.1.val + t * d e.2 e.1.val = (dst Y e).val :=
      (he e.2 e.1.val).symm.trans (Holland.orbit_step X p e.1 e.2).symm
    have h := hg.cotree_bound (dst := dst Y) (P := U.OnTree)
      (p := v) (x := Subtype.val) Subtype.val_injective ht.1.ne' hedge U.connected
    exact two_of_ncard h.1 h.2
  · intro w h
    exact (ra w).1 (by rw [← hv w]; exact h)
  · intro w h
    exact (rb w).1 (by rw [← hv w]; exact h)
  · intro w h
    exact inv w ((hv w).symm.trans (congrArg Subtype.val h))

end K1252.Path
