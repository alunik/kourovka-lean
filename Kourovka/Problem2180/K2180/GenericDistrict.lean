import K2180.GenericInstall
import K2180.GenericGuard

/-! Independent parameters on arbitrarily many separated sites.
A single visited copy identifies the local site for an entire protected
orbit. No default site is needed if there are no protected points. -/

noncomputable section
namespace K2180.Generic.Fibers
open Set History Ports
open scoped Classical

variable {I T : Type} {d : ℕ} (L : Fibers I d) (w : Word d) (a : Fin d)
  {S : Set I} (site : S → T)

def slice (t : T) : Set I := {i | ∃ hi : i ∈ S, site ⟨i,hi⟩ = t}

def district (t : T) := L.protectedSet w (L.calls a (slice site t))
def region (S : Set I) := L.protectedSet w (L.calls a S)

def actual (q : T → Line) (i : I) : Line :=
  if hi : i ∈ S then q (site ⟨i,hi⟩) else 1

def alongSite (q : T → Line) (i : I) : Line :=
  if h : ∃ t, i ∈ L.district w a site t then q h.choose else 1

def Distinct : Prop := Pairwise fun t u =>
  Disjoint (L.district w a site t) (L.district w a site u)

theorem region_iff (i : I) :
    i ∈ L.region w a S ↔ ∃ t, i ∈ L.district w a site t := by
  constructor
  · rintro ⟨n,b,u,v,he,ha,hi⟩
    exact ⟨site ⟨_,hi⟩,n,b,u,v,he,ha,hi,rfl⟩
  · rintro ⟨t,n,b,u,v,he,ha,hi,_⟩
    exact ⟨n,b,u,v,he,ha,hi⟩

variable {L w a site}

theorem Distinct.at_site (h : L.Distinct w a site) (q : T → Line) {i : I} {t : T}
    (hi : i ∈ L.district w a site t) : L.alongSite w a site q i = q t := by
  have ex : ∃ t, i ∈ L.district w a site t := ⟨t,hi⟩
  rw [alongSite,dite_eq_left ex]
  have e : ex.choose = t := by
    by_contra hn
    exact disjoint_left.mp (h hn) ex.choose_spec hi
  rw [e]

theorem Distinct.same (h : L.Distinct w a site) (q : T → Line)
    (i : I) (hi : i ∈ L.region w a S) :
    L.alongSite w a site q (L.walk w i) = L.alongSite w a site q i := by
  obtain ⟨t,ht⟩ := (L.region_iff w a site i).mp hi
  have ht' : L.walk w i ∈ L.district w a site t := (L.protected_iff _ _ i).mpr ht
  rw [h.at_site q ht', h.at_site q ht]

theorem Distinct.aligned (h : L.Distinct w a site) (q : T → Line) :
    L.Aligned w (L.region w a S) (mark a S) (actual site q) (L.alongSite w a site q) := by
  intro i _ b u v he hm
  have hc : L.walk v i ∈ L.calls a S b := by
    by_contra hn
    exact hm (ite_eq_right hn)
  let j := L.entry b (L.walk v i)
  have hj : j ∈ S := hc.2
  have ht : i ∈ L.district w a site (site ⟨j,hj⟩) :=
    L.protected_shields w _ b u v he i ⟨hc.1,hj,rfl⟩
  rw [h.at_site q ht]
  exact dite_eq_left hj

theorem distinct_of_barriers {s : Tuple d} {x : I → ℝ} (h : L.Labelled s x)
    {R : ℝ} {l r : T → ℝ} (hl : ∀ t, eval s w (l t) = l t)
    (hr : ∀ t, eval s w (r t) = r t)
    (sep : Pairwise fun t u => Disjoint (Ioo (l t) (r t)) (Ioo (l u) (r u)))
    (bound : ∀ b u v, w = u ++ b :: v → ∀ z, |eval s v z - z| ≤ R)
    (band : ∀ t b j, j ∈ L.calls a (slice site t) b →
      x j ∈ Ioo (l t + R) (r t - R)) : L.Distinct w a site := by
  intro t u hne
  exact disjoint_left.mpr fun i hi hj => disjoint_left.mp (sep hne)
    (h.localize (hl t) (hr t) R bound (band t) hi)
    (h.localize (hl u) (hr u) R bound (band u) hj)

end K2180.Generic.Fibers
