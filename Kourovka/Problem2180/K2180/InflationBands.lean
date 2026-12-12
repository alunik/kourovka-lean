import K2180.InflationFrame
import K2180.TransportMarkers

/-! Choosing both cuts at each marker with a uniform finite test. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set K2179.Recurrence K2179.Baseline
open K2179.Localized (Site chart)
open K2179.Selectors (word_eq word_shrink)
open Transport (Markers GuardBand)
open Local (Sites Law label)
variable {C : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair C D r} {M : Markers P}
variable {f g : ℝ ≃o ℝ} {R : ℝ}

def Bands (M : Markers P) (R : ℝ) (f : ℝ ≃o ℝ) : Prop :=
  ∀ i, (∃ x ∈ Ioo (M.t i - R) (M.t i), Admissible f x) ∧
       (∃ x ∈ Ioo (M.t i) (M.t i + R), Admissible f x)

def RegularBand (M : Markers P) (a : ℤ → ℝ) : Prop :=
  ∃ r, ∀ i j, label r (M.mark i) = label r (M.mark j) → ∀ x,
    chart (M.mark i) x ∈ Icc (a (2*i)) (a (2*i+1)) ↔
    chart (M.mark j) x ∈ Icc (a (2*j)) (a (2*j+1))

theorem label_iff (n : ℕ) (p q : Site) :
    label n p = label n q ↔
      (if p.2 = q.2 then Straight ternary n (2*p.1) (2*q.1)
       else Reversed ternary n (2*p.1) (2*q.1)) := by
  rcases p with ⟨p,a⟩; rcases q with ⟨q,b⟩
  cases a <;> cases b <;> simp only [label,K2179.LocalRules.doubled,↓reduceIte,
    Bool.false_eq_true,Bool.true_eq_false]
  · rw [word_eq]
    constructor
    · rintro ⟨e,h⟩
      refine ⟨e,fun i hi => ?_⟩
      have t := h (-i) (by omega)
      simpa [K2179.Selectors.sign] using t
    · rintro ⟨e,h⟩
      refine ⟨e,fun i hi => ?_⟩
      simpa [K2179.Selectors.sign,sub_eq_add_neg] using congrArg Bool.not (h (-i) (by omega))
  · exact ⟨fun h => reverse_back (reversed_iff_backWord.mpr h.symm),
      fun h => (reversed_iff_backWord.mp (reverse_back h)).symm⟩
  · exact ⟨fun h => reversed_iff_backWord.mpr h,fun h => reversed_iff_backWord.mp h⟩
  · exact ⟨fun h => straight_iff_frontWord.mpr h,fun h => straight_iff_frontWord.mp h⟩

namespace Bands
variable (h : Bands M R f)

def left (i : ℤ) := cut (f := f) (U := Ioo (M.t i-R) (M.t i))
  (h i).1 (frame (2*M.pos i))
def right (i : ℤ) := cut (f := f) (U := Ioo (M.t i) (M.t i+R))
  (h i).2 (frame (2*M.pos i))

theorem lo (i : ℤ) : h.left i ∈ Ioo (M.t i-R) (M.t i) ∧ Admissible f (h.left i) :=
  cut_spec (h i).1 _
theorem hi (i : ℤ) : h.right i ∈ Ioo (M.t i) (M.t i+R) ∧ Admissible f (h.right i) :=
  cut_spec (h i).2 _

def values (n : ℤ) := if n%2 = 0 then h.left (n/2) else h.right (n/2)

theorem even (i : ℤ) : h.values (2*i) = h.left i := by
  rw [values,ite_eq_left (show 2*i%2 = 0 by omega),show 2*i/2=i by omega]
theorem odd (i : ℤ) : h.values (2*i+1) = h.right i := by
  rw [values,ite_eq_right (show ¬(2*i+1)%2 = 0 by omega),show (2*i+1)/2=i by omega]

theorem guard : GuardBand M.t R h.values := by
  constructor
  · intro i; rw [h.even]; exact (h.lo i).1.1.le
  · intro i; rw [h.odd]; exact (h.hi i).1.2.le
  · intro i; rw [h.even,h.odd]; exact ⟨(h.lo i).1.2,(h.hi i).1.1⟩

theorem live (i : ℤ) : Admissible f (h.values i) := by
  unfold values; split
  · exact (h.lo _).2
  exact (h.hi _).2

theorem straight {n : ℕ} (hr : RuleAt ternary f R n) {i j : ℤ}
    (e : Straight ternary n (2*M.pos i) (2*M.pos j)) :
    h.left j = tr (M.pos j - M.pos i) (h.left i) ∧
    h.right j = tr (M.pos j - M.pos i) (h.right i) := by
  let k := M.pos j - M.pos i
  have kdef : (k:ℝ) = M.t j - M.t i := by unfold k Markers.t; push_cast; rfl
  have align := aligned_tr (k := k) (by unfold k; omega) e.center
  have eq (x : ℝ) (a : M.t i-R ≤ x) (b : x ≤ M.t i+R) :
      f (tr k x) = tr k (f x) := by
    have hx : |x - (↑(2*M.pos i : ℤ) : ℝ)/2| ≤ R := by
      unfold Markers.t at a b
      push_cast; exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hh := (hr _ _ _ hx).1 e
    rw [tr_val,tr_val,kdef]
    push_cast at hh
    simpa only [Markers.t,show ((2:ℝ)*M.pos j-2*M.pos i)/2 = M.pos j-M.pos i by ring] using hh
  constructor
  · refine cut_eq (h i).1 (h j).1 align ?_ isOpen_Ioo isOpen_Ioo (.inl (tr_mono _)) ?_
    · intro x; rw [tr_val,kdef]
      simp only [mem_Ioo]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
    · rintro x ⟨u,v⟩; exact eq x u.le (by linarith)
  · refine cut_eq (h i).2 (h j).2 align ?_ isOpen_Ioo isOpen_Ioo (.inl (tr_mono _)) ?_
    · intro x; rw [tr_val,kdef]
      simp only [mem_Ioo]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
    · rintro x ⟨u,v⟩; exact eq x (by linarith) v.le

theorem reversed {n : ℕ} (hr : RuleAt ternary f R n) {i j : ℤ}
    (e : Reversed ternary n (2*M.pos i) (2*M.pos j)) :
    h.left j = rf (M.pos j + M.pos i) (h.right i) ∧
    h.right j = rf (M.pos j + M.pos i) (h.left i) := by
  let k := M.pos j + M.pos i
  have kdef : (k:ℝ) = M.t j + M.t i := by unfold k Markers.t; push_cast; rfl
  have align := aligned_rf (k := k) (by unfold k; omega) e.center
  have eq (x : ℝ) (a : M.t i-R ≤ x) (b : x ≤ M.t i+R) :
      f (rf k x) = rf k (f x) := by
    have hx : |x - (↑(2*M.pos i : ℤ) : ℝ)/2| ≤ R := by
      unfold Markers.t at a b
      push_cast; exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hh := (hr _ _ _ hx).2 e
    rw [rf_val,rf_val,kdef]
    push_cast at hh
    simpa only [Markers.t,show ((2:ℝ)*M.pos j+2*M.pos i)/2 = M.pos j+M.pos i by ring] using hh
  constructor
  · refine cut_eq (h i).2 (h j).1 align ?_ isOpen_Ioo isOpen_Ioo (.inr (rf_anti _)) ?_
    · intro x; rw [rf_val,kdef]
      simp only [mem_Ioo]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
    · rintro x ⟨u,v⟩; exact eq x (by linarith) v.le
  · refine cut_eq (h i).1 (h j).2 align ?_ isOpen_Ioo isOpen_Ioo (.inr (rf_anti _)) ?_
    · intro x; rw [rf_val,kdef]
      simp only [mem_Ioo]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
    · rintro x ⟨u,v⟩; exact eq x u.le (by linarith)

theorem regular (hf : Law f) : RegularBand M h.values := by
  obtain ⟨n,hn⟩ := hf.windows R
  refine ⟨n,fun i j e x => ?_⟩
  rw [h.even,h.odd,h.even,h.odd]
  have w := (label_iff _ _ _).mp e
  split at w
  · rename_i u
    obtain ⟨a,b⟩ := h.straight hn (i := i) (j := j) w
    rw [a,b,tr_val,tr_val,Int.cast_sub]
    simp only [mem_Icc,Markers.pos,chart,u]
    split <;> constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
  · rename_i u
    obtain ⟨a,b⟩ := h.reversed hn (i := i) (j := j) w
    rw [a,b,rf_val,rf_val,Int.cast_add]
    simp only [mem_Icc,Markers.pos,chart]
    cases hi : (M.mark i).2 <;> cases hj : (M.mark j).2 <;>
      simp [hi,hj] at u ⊢ <;>
      constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

end Bands
#print axioms Bands.regular
end K2180.Inflation
