import K2180.GenericSites
import K2180.Sparsify

/-! Bounded supports and insulation for the marked tuple. The same barriers
apply to every value on a new occurrence, since only the unmodified tuple
is needed in choosing the protected trajectories. -/

noncomputable section
namespace K2180.Generic
open Set History Ports Fibers Local
open K2179.Localized (chart Site I₀)
open scoped Classical

variable {α β κ : Type} {d : ℕ} {s : Tuple d} {a : Fin d} {C : κ → Chart}
  {p : Unit → Line} {U V : Sites} {A E : Pattern α} {w : Word d}

def center (j : Site) := (j.1 : ℝ)

lemma in_window (j : Site) (u : ℝ) (hu : u ∈ I₀) :
    chart j u ∈ Ioo (center j - 2) (center j + 2) := by
  obtain ⟨hl,hr⟩ : -2 < u ∧ u < 2 := hu
  unfold chart center
  split <;> constructor <;> linarith

lemma port_window (A E : Pattern α) (b : Letter d) (y : ℝ)
    (hy : y ∈ portSet (common (Pattern.ports U A E)) a b) :
    ∃ j : U.T, y ∈ Ioo (center j - 2) (center j + 2) := by
  rcases b with ⟨k,_|_⟩
  · obtain ⟨⟨j,i⟩,u,rfl⟩ : Recursion.Hit (Pattern.boxes U E) y := hy.2
    exact ⟨j,in_window j _ (E.inside i u)⟩
  · obtain ⟨⟨j,i⟩,u,rfl⟩ : Recursion.Hit (Pattern.boxes U A) y := hy.2
    exact ⟨j,in_window j _ (A.inside i u)⟩

lemma budget_suffix {R : ℝ} (h : K2179.Barriers.Budget (signed s) w R)
    (b : Letter d) (u v : Word d) (he : w = u ++ b :: v) (y : ℝ) :
    |eval s v y - y| ≤ R := by
  rw [apply_eval]
  exact h y (u ++ [b]) v (by simpa using he.symm)

namespace Insertion
variable (D : Insertion s a (common (Pattern.ports U A E)) C p)

abbrev sites := D.bySite Prod.fst

lemma start_image (j : U.T × α) :
    D.base a (D.start j).val = Pattern.boxes U E j (assigned D.f () D.x) := by
  change marked s a _ p D.f a ((common (Pattern.ports U A E)).input j D.x) = _
  rw [marked,Function.update_self,D.carry.changed]
  rfl

lemma call_window (t : U.T) (b : Letter d) (i : D.I)
    (hi : i ∈ D.fibers.calls a (slice D.sites t) b) :
    i.val ∈ Ioo (center t - 2) (center t + 2) := by
  obtain ⟨hb,hj,he⟩ := hi
  obtain ⟨j,hj'⟩ := show ∃ j, D.start j = D.fibers.entry b i from hj
  have ht : j.1 = t := by
    have hh : D.start j ∈ D.S := ⟨j,rfl⟩
    exact (D.bySite_start Prod.fst j hh).symm.trans
      ((congrArg D.sites (show (⟨D.start j,hh⟩ : D.S) = ⟨_,hj⟩ from
        Subtype.ext hj')).trans he)
  rw [← ht]
  rcases b with ⟨b,_|_⟩
  · change b = a at hb
    subst b
    change D.start j = (D.fibers.act a).symm i at hj'
    have ee : D.fibers.act a (D.start j) = i := (Equiv.eq_symm_apply _).mp hj'
    rw [← ee]
    change D.base a (D.start j).val ∈ _
    rw [D.start_image]
    exact in_window j.1 _ (E.inside j.2 _)
  · change D.start j = i at hj'
    rw [← hj']
    exact in_window j.1 _ (A.inside j.2 _)

structure Stops (w : Word d) (R : ℝ) where
  l : U.T → ℝ
  r : U.T → ℝ
  budget : K2179.Barriers.Budget (signed D.base) w R
  left : ∀ j, eval D.base w (l j) = l j
  right : ∀ j, eval D.base w (r j) = r j
  apart : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))
  margin : ∀ j, l j + R ≤ center j - 2 ∧ center j + 2 ≤ r j - R

variable {D} {R : ℝ} (F : D.Stops w R)

namespace Stops

include F

lemma band (t : U.T) (b : Letter d) (i : D.I)
    (hi : i ∈ D.fibers.calls a (slice D.sites t) b) :
    i.val ∈ Ioo (F.l t + R) (F.r t - R) := by
  have h := D.call_window t b i hi
  exact ⟨lt_of_le_of_lt (F.margin t).1 h.1,lt_of_lt_of_le h.2 (F.margin t).2⟩

theorem distinct : D.fibers.Distinct w a D.sites :=
  distinct_of_barriers D.labelled F.left F.right F.apart (budget_suffix F.budget) F.band

theorem inside (t : U.T) {i : D.I} (hi : i ∈ D.fibers.district w a D.sites t) :
    i.val ∈ Ioo (F.l t) (F.r t) :=
  D.labelled.localize (F.left t) (F.right t) R (budget_suffix F.budget) (F.band t) hi

theorem trace (t : U.T) {i : D.I} (hi : i ∈ D.fibers.district w a D.sites t)
    (b : Letter d) (u v : Word d) (he : w = u ++ b :: v) :
    (D.fibers.walk v i).val ∈ Ioo (F.l t - R) (F.r t + R) := by
  have hl := F.inside t hi
  have ht := D.labelled.walk v i
  change (D.fibers.walk v i).val = eval D.base v i.val at ht
  rw [ht]
  obtain ⟨l,r⟩ := abs_le.mp (budget_suffix F.budget b u v he i.val)
  exact ⟨by linarith [hl.1], by linarith [hl.2]⟩

theorem away {A' E' : Pattern β}
    (far : ∀ t : U.T, ∀ j : V.T, Disjoint (Ioo (F.l t - R) (F.r t + R))
       (Ioo (center j - 3) (center j + 3))) :
    D.fibers.Away w (D.fibers.region w a D.S) (Pattern.ports V A' E') a := by
  intro i hi b u v he z hz
  obtain ⟨t,ht⟩ := (D.fibers.region_iff w a D.sites i).mp hi
  obtain ⟨j,hj⟩ := port_window (U := V) (a := a) A' E' b _ hz
  have h := D.cover.bounded (D.fibers.box (D.fibers.walk v i) z)
  change |D.cover.π (D.box (D.fibers.walk v i) z) - D.fibers.box (D.fibers.walk v i) z| ≤ 1 at h
  rw [D.collapse] at h
  obtain ⟨l,r⟩ := abs_le.mp h
  exact disjoint_left.mp (far t j) (F.trace t ht b u v he)
    ⟨by linarith [hj.1],by linarith [hj.2]⟩

end Stops
end Insertion
end K2180.Generic
