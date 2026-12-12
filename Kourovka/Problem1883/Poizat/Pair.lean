import Poizat.Tests

open Set Filter
open scoped Classical
namespace Poizat
noncomputable section
variable {G : Type*}

/-- A test is imposed on every subblock using at most r positions. -/
def checkSub (r : ℕ) (P : Finset G → Prop) (s : Finset G) : Prop :=
  ∀ t ⊆ s, t.card ≤ r → P t

def validTest (T : Tests G) (r : ℕ) (P : Finset G → Prop) : Prop :=
  ∀ U ∈ T r, ∀ᶠ t in (U : Filter (Finset G)), P t

structure Closed (T : Tests G) (k : ℕ) : Prop where
  fin : ∀ r ≤ k, (T r).Finite
  bound : ∀ r ≤ k, ∀ U ∈ T r, ∀ᶠ t in (U : Filter (Finset G)), t.card ≤ r
  zero : T 0 = {(pure ∅ : Ultrafilter (Finset G))}
  prod : ∀ a b, a + b ≤ k → ∀ U ∈ T a, ∀ V ∈ T b, joinU U V ∈ T (a+b)

theorem join_test {T : Tests G} {k : ℕ} (c : Closed T (k+1))
    {Q R : Blocks G} (hQ : Covers T k Q) (hR : Covers T k R)
    {r : ℕ} (hr : r ≤ k+1) {P : Finset G → Prop} (hp : validTest T r P)
    (hq : ∀ᶠ s in (Q : Filter (Finset G)), checkSub r P s)
    (hu : ∀ᶠ s in (R : Filter (Finset G)), checkSub r P s) :
    ∀ᶠ s in (joinU Q R : Filter (Finset G)), checkSub r P s := by
  rw [ev_join]
  have mixed (a : ℕ) (ha : a ∈ Finset.Ico 1 r) :
      ∀ᶠ s in (Q : Filter (Finset G)), ∀ᶠ t in (R : Filter (Finset G)),
        ∀ u ⊆ s, u.card ≤ a → ∀ v ⊆ t, v.card ≤ r - a → P (u ∪ v) := by
    rw [Finset.mem_Ico] at ha
    have step : validTest T a (fun u => ∀ᶠ t in (R : Filter (Finset G)),
        checkSub (r-a) (fun v => P (u ∪ v)) t) := by
      intro U hU
      have allV : ∀ᶠ u in (U : Filter (Finset G)),
          validTest T (r-a) (fun v => P (u ∪ v)) := by
        apply (eventually_all_finite (c.fin (r-a) (by omega))).mpr
        intro V hV
        have hm := c.prod a (r-a) (by omega) U hU V hV
        rw [Nat.add_sub_of_le (by omega : a ≤ r)] at hm
        exact ev_join.mp (hp _ hm)
      exact allV.mono fun _ h => hR _ (by omega) _ h
    apply (hQ a (by omega) _ step).mono
    intro s hs
    have ht : ∀ᶠ t in (R : Filter (Finset G)), ∀ u ∈ s.powerset,
        u.card ≤ a → checkSub (r-a) (fun v => P (u ∪ v)) t := by
      apply (eventually_all_finset _).mpr
      intro u h
      by_cases hu' : u.card ≤ a
      · exact (hs u (Finset.mem_powerset.mp h) hu').mono fun _ hh _ => hh
      · exact Eventually.of_forall fun _ hh => (hu' hh).elim
    exact ht.mono fun _ h u us => h u (Finset.mem_powerset.mpr us)
  have allA := (eventually_all_finset _).mpr mixed
  filter_upwards [allA, hq] with s hs hs'
  have allB := (eventually_all_finset _).mpr hs
  filter_upwards [allB, hu] with t ht ht'
  intro w hw hwc
  by_cases hws : w ⊆ s
  · exact hs' w hws hwc
  by_cases hwt : w ⊆ t
  · exact ht' w hwt hwc
  let u := w ∩ s
  let v := w \ s
  have su : u ⊆ s := Finset.inter_subset_right
  have sv : v ⊆ t := by
    intro x hx
    obtain ⟨hxw, hxs⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hw hxw)).resolve_left hxs
  have eq : u ∪ v = w := by ext; simp [u, v]; tauto
  have cd : u.card + v.card = w.card := by
    rw [← Finset.card_union_of_disjoint, eq]
    exact Finset.disjoint_left.mpr fun x hx hv => (Finset.mem_sdiff.mp hv).2 (su hx)
  have pu : 0 < u.card := by
    by_contra! h
    have he := Finset.card_eq_zero.mp (by omega : u.card = 0)
    rw [he, Finset.empty_union] at eq
    exact hwt (eq ▸ sv)
  have pv : 0 < v.card := by
    by_contra! h
    have he := Finset.card_eq_zero.mp (by omega : v.card = 0)
    rw [he, Finset.union_empty] at eq
    exact hws (eq ▸ su)
  rw [← eq]
  exact ht u.card (Finset.mem_Ico.mpr (by omega)) u su le_rfl v sv (by omega)

end
end Poizat
