import K2180.GenericRead
import K2180.RecursionMatch

/-! Transport the signed trajectories and correction templates through
an additional enlargement. No countable pasting is lifted as a pasting. -/

noncomputable section
namespace K2180.Generic.Fibers
open Set History
open scoped Classical

variable {I T : Type} {J : T → Type} {d : ℕ} {L : Fibers I d}
  {w : Word d} {a : Fin d} {S W : Set I} {site : S → T} {H : I → ℤ}
  {Y Y' : T → Recursion.Chart} {c c' : ∀ t, J t → Recursion.Chart} {box : I → Recursion.Chart}
  {E : Recursion.Enlargement} {s s' : Tuple d} {q q' : T → Line}

lemma Coherent.along_one (h : L.Coherent s) : L.Along s w W H (fun _ => 1) := by
  intro i _ b _ _ _ z
  rw [base_signed h,one_zpow]
  rfl

lemma enlarged_protected (hb : ∀ i, E.maps (L.box i) (box i)) (w : Word d)
    (a : Fin d) (S : Set I) :
    (L.enlarged box hb).protectedSet w ((L.enlarged box hb).calls a S) =
      L.protectedSet w (L.calls a S) := by
  ext i
  simp only [protectedSet,exposed,mem_ofPred_eq,enlarged_walk]
  rfl

lemma enlarged_region (hb : ∀ i, E.maps (L.box i) (box i)) (w : Word d)
    (a : Fin d) (S : Set I) : (L.enlarged box hb).region w a S = L.region w a S :=
  enlarged_protected hb w a S

lemma enlarged_district (hb : ∀ i, E.maps (L.box i) (box i)) (w : Word d)
    (a : Fin d) (site : S → T) (t : T) :
    (L.enlarged box hb).district w a site t = L.district w a site t :=
  enlarged_protected hb w a (slice site t)

lemma enlarged_site (hb : ∀ i, E.maps (L.box i) (box i)) (w : Word d)
    (a : Fin d) (site : S → T) (q : T → Line) :
    (L.enlarged box hb).alongSite w a site q = L.alongSite w a site q := by
  have hd := funext (enlarged_district hb w a site)
  funext i
  unfold alongSite
  rw [hd]

theorem Distinct.enlarged (h : L.Distinct w a site) (hb : ∀ i, E.maps (L.box i) (box i)) :
    (L.enlarged box hb).Distinct w a site := by
  intro t u hne
  rw [enlarged_district,enlarged_district]
  exact h hne

theorem Target.enlarged (h : L.Target w a site H Y c)
    (hb : ∀ i, E.maps (L.box i) (box i))
    (hy : ∀ t, E.maps (Y t) (Y' t)) (hc : ∀ t j, E.maps (c t j) (c' t j)) :
    (L.enlarged box hb).Target w a site H Y' c' := by
  intro t
  have hover : (L.enlarged box hb).Over w a site H t = L.Over w a site H t := by
    unfold Over
    rw [enlarged_district]
  rw [hover]
  apply Recursion.Enlargement.same_ranges (L := E) _ _ (h t)
  · intro j
    have e := E.comp (hy t) (hc t j)
    exact e
  · intro j
    exact hb j.val

theorem along_site_maps (L : Fibers I d) (w : Word d) (a : Fin d) (site : S → T)
    (hq : ∀ t, E.maps (q t) (q' t)) (hu : E.maps id id) (i : I) :
    E.maps (L.alongSite w a site q i) (L.alongSite w a site q' i) := by
  unfold alongSite
  split
  · exact hq _
  · exact hu

theorem Along.enlarged_site (h : L.Along s w (L.region w a S) H (L.alongSite w a site q))
    (hb : ∀ i, E.maps (L.box i) (box i))
    (hs : ∀ b, E.maps (s b) (s' b)) (hq : ∀ t, E.maps (q t) (q' t)) (hu : E.maps id id)
    (binary : ∀ i, H i = 0 ∨ H i = 1) :
    (L.enlarged box hb).Along s' w ((L.enlarged box hb).region w a S) H
      ((L.enlarged box hb).alongSite w a site q') := by
  rw [enlarged_region,Fibers.enlarged_site]
  exact h.enlarged hb hs (along_site_maps _ _ _ _ hq hu) binary

theorem read_lift {k k' : Line}
    (h : (L.restricted (L.region w a S)).Follows k 1 (pow H (L.alongSite w a site q)))
    (hb : ∀ i, E.maps (L.box i) (box i)) (hk : E.maps k k')
    (hq : ∀ t, E.maps (q t) (q' t)) (hu : E.maps id id)
    (binary : ∀ i, H i = 0 ∨ H i = 1) :
    ((L.enlarged box hb).restricted ((L.enlarged box hb).region w a S)).Follows k' 1
      (pow H ((L.enlarged box hb).alongSite w a site q')) := by
  rw [enlarged_region,enlarged_site]
  intro i z
  have e := maps_height _ _ (hb i.val) (along_site_maps L w a site hq hu i.val)
    (H i.val) (binary i.val)
  exact Recursion.Enlargement.agree (E.comp hk (hb i.val)) e (h i) z

end K2180.Generic.Fibers
