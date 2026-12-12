import K2180.GenericDistrict
import K2180.GenericLift

/-! Translation from site coordinates to the fiber description.
A correspondence persists through arbitrary later enlargements. -/

noncomputable section
namespace K2180.Generic.Fibers
open Set History Ports Function
open scoped Classical

variable {I T α : Type} {d : ℕ} {a ref : Fin d} {L : Fibers I d}
  {S : Set I} {site : S → T} {B B' : Copies α T} {s s₀ t : Tuple d}
  {w k c : Word d} {H : I → ℤ} {p q : T → Line}

structure Corresponds (L : Fibers I d) (a : Fin d) {S : Set I} (site : S → T)
    (B : Copies α T) where
  index : α → S
  onto : Surjective index
  place : ∀ j, site (index j) = B.place j
  input : ∀ j z, B.input j z = L.box (index j).val z
  output : ∀ j z, B.output j z = L.box (L.act a (index j).val) z

namespace Corresponds

variable (D : L.Corresponds a site B)

lemma actual_index (p : T → Line) (j : α) :
    actual site p (D.index j).val = p (B.place j) := by
  rw [actual,dite_eq_left (D.index j).property]
  exact congrArg p (D.place j)

include D

theorem carries (h : Carries B (s a) p) : Carries (L.copyPorts a S) (s a) (actual site p) := by
  intro i z
  obtain ⟨j,rfl⟩ := D.onto i
  change s a (L.box (D.index j).val z) =
    L.box (L.act a (D.index j).val) (actual site p (D.index j).val z)
  rw [← D.input,← D.output,D.actual_index,h]

theorem replacement (h : Carries B (s a) p) (q : T → Line) :
    replace s a B p q = replace s a (L.copyPorts a S) (actual site p) (actual site q) := by
  funext b
  by_cases hb : b = a
  · subst b
    ext z
    rw [replace,replace,Function.update_self,Function.update_self]
    by_cases hz : Recursion.Hit B.input z
    · obtain ⟨j,y,rfl⟩ := hz
      rw [h.changed q,D.output,D.input]
      have e := ((D.carries h).changed (actual site q)) (D.index j) y
      change _ = L.box (L.act a (D.index j).val) (actual site q (D.index j).val y) at e
      rw [D.actual_index] at e
      exact e.symm
    · rw [h.off _ hz]
      symm
      apply (D.carries h).off
      rintro ⟨i,y,e⟩
      obtain ⟨j,rfl⟩ := D.onto i
      exact hz ⟨j,y,(D.input j y).trans e⟩
  · simp only [replace,Function.update_of_ne hb]

theorem along (h : Carries B (s a) p)
    (sep : L.Distinct w a site) (hd : ∀ b i, mark a S b i = H (L.act b i) - H i)
    (old : L.Along s w (L.region w a S) H (L.alongSite w a site p)) (q : T → Line) :
    L.Along (replace s a B p q) w (L.region w a S) H (L.alongSite w a site q) := by
  rw [D.replacement h]
  exact old.replaced (D.carries h) (sep.aligned q) hd

theorem conjugacy (h : Carries B (s a) (fun _ => 1))
    (sep : L.Distinct w a site) (hd : ∀ b i, mark a S b i = H (L.act b i) - H i)
    (old : L.Along s w (L.region w a S) H (fun _ => 1)) (q : T → Line) :
    let K := L.write (L.region w a S) (pow H (L.alongSite w a site q))
    eval (replace s a B (fun _ => 1) q) w = K * eval s w * K⁻¹ := by
  let W := L.region w a S
  let Q := L.alongSite w a site q
  have inv : ∀ i, L.walk w i ∈ W ↔ i ∈ W := L.protected_iff _ _
  have he : L.alongSite w a site (fun _ => 1) = fun _ => 1 := by
    funext i
    simp [alongSite]
  have ht := D.along h sep hd (by rw [he]; exact old) q
  have base := old.word inv
  simp only [one_zpow] at base
  let K := L.write W (pow H Q)
  have readout : (L.restricted W).Follows K 1 (pow H Q) :=
    fun i z => L.write_on W _ i z
  have guard := old.confined (L.protected_shields w (L.calls a S))
  apply (L.restricted W).conjugate (L.protectedPerm w W inv) (pow H Q)
    (fun i => Q i.val ^ (H (L.walk w i.val) - H i.val)) base (ht.word inv) readout
  · intro i
    change Q i.val ^ (H (L.walk w i.val) - H i.val) * Q i.val ^ H i.val =
      Q (L.walk w i.val) ^ H (L.walk w i.val)
    rw [show Q (L.walk w i.val) = Q i.val from sep.same q i.val i.property,
      ← zpow_add,sub_add_cancel]
  · intro z hz
    have hz' := mt ((L.restricted W).image_iff base z).mp hz
    rw [L.write_off W _ z hz,L.write_off W _ _ hz',D.replacement h]
    rw [apply_eval,apply_eval]
    refine Correction.first_visit _ _ (L.D (L.calls a S)) ?_ _ _ (mt (@guard z) hz)
    intro b y hy
    exact replace_fixed (D.carries h) _ b y (mt (fun hh => L.port_mask a S b hh) hy)

theorem correct (h : Carries B (s a) (fun _ => 1)) (ht : t = replace s a B (fun _ => 1) q)
    (sep : L.Distinct w a site) (hd : ∀ b i, mark a S b i = H (L.act b i) - H i)
    (old : L.Along s w (L.region w a S) H (fun _ => 1))
    (anchor : eval s w = eval t c * t ref * (eval t c)⁻¹)
    (readout : eval t k = L.write (L.region w a S) (pow H (L.alongSite w a site q))) :
    Correct t ref w k c := by
  rw [correct_iff,← anchor,readout,ht]
  exact D.conjugacy h sep hd old q

def update (h : Carries B (s a) p) (ht : t = replace s a B p q) (href : ref ≠ a)
    (sep : L.Distinct w a site) (hd : ∀ b i, mark a S b i = H (L.act b i) - H i)
    (original : L.Along s₀ w (L.region w a S) H (fun _ => 1))
    (old : L.Along s w (L.region w a S) H (L.alongSite w a site p))
    (anchor : eval s₀ w = eval s c * s ref * (eval s c)⁻¹)
    (controller : eval t c = eval s c)
    (readout : (L.restricted (L.region w a S)).Follows (eval s k) 1
      (pow H (L.alongSite w a site p)))
    (revise : eval t k = L.write (L.region w a S) (ratio H
        (L.alongSite w a site p) (L.alongSite w a site q)) * eval s k) :
    Update s t ref w k c :=
  Fibers.update (D.carries h) (ht.trans (D.replacement h q)) href (L.port_mask a S)
    (L.protected_shields _ _) (L.protected_iff _ _) (sep.same q) original old
    (by rw [ht]; exact D.along h sep hd old q) anchor controller readout revise

def enlarged {E : Recursion.Enlargement} {box : I → Recursion.Chart}
    (hb : ∀ i, E.maps (L.box i) (box i))
    (hi : ∀ j, E.maps (B.input j) (B'.input j))
    (ho : ∀ j, E.maps (B.output j) (B'.output j))
    (hp : ∀ j, B.place j = B'.place j) :
    (L.enlarged box hb).Corresponds a site B' where
  index := D.index
  onto := D.onto
  place j := (D.place j).trans (hp j)
  input j := Recursion.Enlargement.agree (hi j) (hb _) (D.input j)
  output j := Recursion.Enlargement.agree (ho j) (hb _) (D.output j)

end Corresponds

end K2180.Generic.Fibers
