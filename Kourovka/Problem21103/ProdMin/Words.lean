import ProdMin.WordsCore
import ProdMin.WordsMark

namespace ProdMin
namespace Words

variable {A : Alphabet} {n k : ℕ} {u v w r : List A.I}

/-- Every sufficiently long crossing contains a forbidden segment. If the
concatenation survives at all, the segment occupies the entire word. -/
theorem forced (hk : 0 < k) (hw : k ≤ w.length) (hr : k ≤ r.length)
    (cross : ∀ i ∈ w, ∀ j ∈ r, ∃ t, A.c i j = some (n,k,t)) :
    ¬Live A n (w ++ r) ∧ (red A n (w ++ r) ≠ none →
      w.length = k ∧ r.length = k ∧ Aligned A n (w ++ r)) := by
  let p := w.length - k
  let q := w.length + (k-1)
  have hp : p < w.length := by unfold p; omega
  have hq : w.length ≤ q := by unfold q; omega
  have hi : p < (w ++ r).length := by rw [List.length_append]; omega
  have hj : q < (w ++ r).length := by rw [List.length_append]; unfold q; omega
  have hlt : p < q := lt_of_lt_of_le hp hq
  have hn : ¬ Safe n (q+1-p) (A.c (w ++ r)[p] (w ++ r)[q]) := by
    rw [List.getElem_append_left hp, List.getElem_append_right hq]
    obtain ⟨t, ht⟩ := cross w[p] (List.getElem_mem _) r[q - w.length]
      (List.getElem_mem _)
    rw [ht]
    intro hs
    apply hs le_rfl
    unfold p q
    omega
  have hl : ¬ Live A n (w ++ r) := fun h => hn (h.test p q hi hj hlt)
  refine ⟨hl, ?_⟩
  intro h
  obtain ⟨he, hf, _⟩ := ((possible_of_ne h).test p q hi hj hlt).resolve_left hn
  rw [List.length_append] at hf
  have hww : w.length = k := by unfold p at he; omega
  have hrr : r.length = k := by unfold q at hf; omega
  refine ⟨hww,hrr,?_⟩
  unfold red at h
  rw [ite_eq_right hl] at h
  split at h
  next hp => exact hp.2
  exact (h rfl).elim

/-- The positions of a word in the right half of a concatenation. -/
theorem right_at {α : Type} {a b : List α} (ha : a.length = k) {i : ℕ}
    (hi : i < b.length) {hj : k+i < (a ++ b).length} :
    (a ++ b)[k+i] = b[i] := by
  subst k
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem tags_of_aligned (hw : w.length = k) (hr : r.length = k)
    (h : Aligned A n (w ++ r)) (i : ℕ) (hi : i < w.length) (hj : i < r.length) :
    w[i] < r[i] ∧ A.c w[i] r[i] = some (n,k,i+1) := by
  obtain ⟨d,_,hd,lo,tags⟩ := h
  rw [List.length_append] at hd
  have : d = k := by omega
  subst d
  have h1 : i < (w ++ r).length := by rw [List.length_append]; omega
  have h2 : k+i < (w ++ r).length := by rw [List.length_append]; omega
  have h3 := lo i i (by omega) (by omega) h1 h2
  have h4 := tags i (by omega) h1 h2
  rw [List.getElem_append_left hi, right_at hw hj] at h3 h4
  exact ⟨h3,h4⟩

/-- Crossing two live halves of exactly the tested length never introduces
a forbidden proper segment. -/
theorem possible_append (hw : w.length = k) (hr : r.length = k)
    (lw : Live A n w) (lr : Live A n r)
    (cross : ∀ i ∈ w, ∀ j ∈ r, i < j ∧ ∃ t, A.c i j = some (n,k,t)) :
    Possible A n (w ++ r) := by
  refine ⟨by simp [lw.ne], List.nodup_append'.mpr ⟨lw.nd,lr.nd,?_⟩, ?_⟩
  · intro i hi hj
    exact (lt_irrefl i) (cross i hi i hj).1
  intro i j hi hj hij
  have hl := List.length_append (as := w) (bs := r)
  by_cases h1 : j < w.length
  · have h2 : i < w.length := lt_trans hij h1
    rw [List.getElem_append_left h2, List.getElem_append_left h1]
    exact Or.inl (lw.test i j h2 h1 hij)
  have h3 : w.length ≤ j := Nat.le_of_not_lt h1
  have h4 : j - w.length < r.length := by omega
  rw [List.getElem_append_right h3]
  by_cases h2 : i < w.length
  · rw [List.getElem_append_left h2]
    obtain ⟨_,t,ht⟩ := cross w[i] (List.getElem_mem _) r[j-w.length]
      (List.getElem_mem _)
    by_cases he : j + 1 - i = k+k
    · exact Or.inr ⟨by omega, by omega, k, t, ht⟩
    · left
      rw [ht]
      exact fun _ => he
  · have h5 : w.length ≤ i := Nat.le_of_not_lt h2
    have h6 : i - w.length < r.length := by omega
    rw [List.getElem_append_right h5]
    left
    rw [show j + 1 - i = j - w.length + 1 - (i-w.length) by omega]
    exact lr.test _ _ h6 h4 (by omega)

theorem aligned_append (hk : 0 < k) (hw : w.length = k) (hr : r.length = k)
    (lw : Live A n w) (lr : Live A n r)
    (cross : ∀ i ∈ w, ∀ j ∈ r, i < j ∧ A.c i j = some (n,k,mark w r i j)) :
    Aligned A n (w ++ r) := by
  refine ⟨k,hk,by rw [List.length_append, hw, hr],?_,?_⟩
  · intro i j hi hj h1 h2
    have h3 : i < w.length := by omega
    have h4 : j < r.length := by omega
    rw [List.getElem_append_left h3, right_at hw h4]
    exact (cross _ (List.getElem_mem _) _ (List.getElem_mem _)).1
  · intro i hi h1 h2
    have h3 : i < w.length := by omega
    have h4 : i < r.length := by omega
    rw [List.getElem_append_left h3, right_at hw h4,
      (cross _ (List.getElem_mem _) _ (List.getElem_mem _)).2,
      mark_get w r lw.nd lr.nd i h3 h4]

theorem unique_pair (hu : u.length = k) (hv : v.length = k)
    (hw : w.length = k) (hr : r.length = k) (ha : Aligned A n (w ++ r))
    (cross : ∀ i ∈ w, ∀ j ∈ r, i < j ∧ A.c i j = some (n,k,mark u v i j)) :
    w = u ∧ r = v := by
  have eqs (i : ℕ) (hi : i < w.length) (hj : i < r.length) :
      u[i]? = some w[i] ∧ v[i]? = some r[i] := by
    have h := (tags_of_aligned hw hr ha i hi hj).2
    rw [(cross w[i] (List.getElem_mem _) r[i] (List.getElem_mem _)).2] at h
    apply get_of_mark
    simpa using h
  constructor
  · refine List.ext_getElem (by omega) ?_
    intro i hi hj
    have h := (eqs i hi (by omega)).1
    rw [List.getElem?_eq_getElem hj] at h
    exact (Option.some.inj h).symm
  · refine List.ext_getElem (by omega) ?_
    intro i hi hj
    have h := (eqs i (by omega) hi).2
    rw [List.getElem?_eq_getElem hj] at h
    exact (Option.some.inj h).symm

end Words

open Words

/-- Exactly the two marked words survive in the forward order.
There are no surviving pairs in the reverse order. -/
theorem mixed (A : Alphabet) (n k : ℕ) (u v w r : List A.I)
    (hk : 0 < k) (hu : u.length = k) (hv : v.length = k)
    (hw : k ≤ w.length) (hr : k ≤ r.length)
    (lw : (reduction A).red n w = some w) (lr : (reduction A).red n r = some r)
    (cross : ∀ i ∈ w, ∀ j ∈ r, i < j ∧ A.c i j = some (n,k,mark u v i j)) :
    (reduction A).red n (w ++ r) = (if w = u ∧ r = v then some [] else none) ∧
    (reduction A).red n (r ++ w) = none := by
  have ll : Live A n w := live_iff.mp lw
  have rr : Live A n r := live_iff.mp lr
  have test : ∀ i ∈ w, ∀ j ∈ r, ∃ t, A.c i j = some (n,k,t) :=
    fun i hi j hj => ⟨_,(cross i hi j hj).2⟩
  have fwd := forced (A := A) hk hw hr test
  constructor
  · split
    next h =>
      obtain ⟨rfl,rfl⟩ := h
      have p := possible_append (A := A) hu hv ll rr
        (fun i hi j hj => ⟨(cross i hi j hj).1,test i hi j hj⟩)
      have a := aligned_append (A := A) hk hu hv ll rr cross
      change red A n _ = _
      rw [red, ite_eq_right fwd.1, ite_eq_left ⟨p,a⟩]
    next h =>
      by_contra hh
      obtain ⟨hw',hr',a⟩ := fwd.2 hh
      exact h (unique_pair hu hv hw' hr' a cross)
  · by_contra hh
    have test' : ∀ j ∈ r, ∀ i ∈ w, ∃ t, A.c j i = some (n,k,t) := by
      intro j hj i hi
      rw [A.symm]
      exact test i hi j hj
    obtain ⟨hr',hw',a⟩ := (forced (A := A) hk hr hw test').2 hh
    have h1 : 0 < r.length := by omega
    have h2 : 0 < w.length := by omega
    have back := (tags_of_aligned hr' hw' a 0 h1 h2).1
    exact (not_lt_of_gt back) (cross _ (List.getElem_mem _) _ (List.getElem_mem _)).1

end ProdMin
