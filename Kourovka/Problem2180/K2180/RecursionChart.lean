import Mathlib

/-!
# Oriented interval charts and disjoint substitutions

An increasing or decreasing interval chart takes the real line onto an
open interval, possibly unbounded. Pasting is an order automorphism even
at accumulation points, without a local finiteness hypothesis.
-/
namespace K2180.Recursion
open Set
noncomputable section

abbrev Line := ℝ ≃o ℝ

structure Chart where
  fn : ℝ → ℝ
  sign : StrictMono fn ∨ StrictAnti fn
  cont : Continuous fn

instance : CoeFun Chart (fun _ => ℝ → ℝ) := ⟨Chart.fn⟩

namespace Chart

theorem inj (e : Chart) : Function.Injective e :=
  e.sign.elim (fun h => h.injective) (fun h => h.injective)

theorem convex (e : Chart) : OrdConnected (range e) := by
  apply ordConnected_def.mpr
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact intermediate_value_univ a b e.cont

theorem open_range (e : Chart) : IsOpen (range e) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := exists_lt x
  obtain ⟨b, hb⟩ := exists_gt x
  rcases e.sign with h | h
  · exact Filter.mem_of_superset (Ioo_mem_nhds (h ha) (h hb))
      (Ioo_subset_Icc_self.trans (e.convex.out ⟨a, rfl⟩ ⟨b, rfl⟩))
  · exact Filter.mem_of_superset (Ioo_mem_nhds (h hb) (h ha))
      (Ioo_subset_Icc_self.trans (e.convex.out ⟨b, rfl⟩ ⟨a, rfl⟩))

def comp (e d : Chart) : Chart :=
  ⟨e ∘ d, by
    rcases e.sign with he | he <;> rcases d.sign with hd | hd
    · exact .inl (he.comp hd)
    · exact .inr (he.comp_strictAnti hd)
    · exact .inr (he.comp_strictMono hd)
    · exact .inl (he.comp hd)
   , e.cont.comp d.cont⟩

@[simp] theorem comp_apply (e d : Chart) (x : ℝ) : e.comp d x = e (d x) := rfl

def whole (p : Line) : Chart := ⟨p, .inl p.strictMono, p.continuous⟩

@[simp] theorem whole_apply (p : Line) (x : ℝ) : whole p x = p x := rfl

theorem change_lt (e : Chart) (p : Line) {a b : ℝ} (h : e a < e b) :
    e (p a) < e (p b) := by
  rcases e.sign with he | he
  · exact he (p.strictMono (he.lt_iff_lt.mp h))
  · exact he (p.strictMono (he.lt_iff_gt.mp h))

theorem lt_out (e : Chart) {a y : ℝ} (hy : y ∉ range e) (h : e a < y) (b : ℝ) :
    e b < y :=
  lt_of_not_ge fun h' => hy (e.convex.out ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨h.le,h'⟩)

theorem out_lt (e : Chart) {a x : ℝ} (hx : x ∉ range e) (h : x < e a) (b : ℝ) :
    x < e b :=
  lt_of_not_ge fun h' => hx (e.convex.out ⟨b, rfl⟩ ⟨a, rfl⟩ ⟨h',h.le⟩)

end Chart

variable {α β : Type*}

def Separated (e : α → Chart) : Prop :=
  ∀ ⦃i j : α⦄ ⦃x y : ℝ⦄, e i x = e j y → i = j

theorem Separated.iff_disjoint {e : α → Chart} :
    Separated e ↔ Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) := by
  constructor
  · intro h i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, he⟩
    exact ne (h he.symm)
  · intro h i j x y he
    by_contra ne
    exact disjoint_left.mp (h ne) ⟨x, rfl⟩ ⟨y, he.symm⟩

def Hit (e : α → Chart) (x : ℝ) : Prop := ∃ i a, e i a = x

def write (e : α → Chart) (p : α → Line) (x : ℝ) : ℝ := by
  classical
  exact if h : Hit e x then e h.choose (p h.choose h.choose_spec.choose) else x

variable {e : α → Chart}

theorem write_on (he : Separated e) (p : α → Line) (i : α) (x : ℝ) :
    write e p (e i x) = e i (p i x) := by
  have h : Hit e (e i x) := ⟨i, x, rfl⟩
  rw [write, dite_eq_left h]
  have a := h.choose_spec.choose_spec
  have b : h.choose = i := he a
  generalize h.choose_spec.choose = z at a ⊢
  rw [b] at a ⊢
  rw [(e i).inj a]

theorem write_off (p : α → Line) {x : ℝ} (hx : ¬ Hit e x) :
    write e p x = x := by rw [write,dite_eq_right hx]

theorem write_strict (he : Separated e) (p : α → Line) : StrictMono (write e p) := by
  intro x y h
  by_cases hx : Hit e x
  · obtain ⟨i,a,rfl⟩ := hx
    rw [write_on he]
    by_cases hy : y ∈ range (e i)
    · obtain ⟨b,rfl⟩ := hy
      rw [write_on he]
      exact (e i).change_lt (p i) h
    have h' := (e i).lt_out hy h (p i a)
    by_cases hy' : Hit e y
    · obtain ⟨j,b,rfl⟩ := hy'
      rw [write_on he]
      have hn : e i (p i a) ∉ range (e j) := by
        rintro ⟨c,hc⟩
        have hij : j = i := he hc
        exact hy ⟨b, by rw [hij]⟩
      exact (e j).out_lt hn h' _
    rw [write_off p hy']
    exact h'
  rw [write_off p hx]
  by_cases hy : Hit e y
  · obtain ⟨j,b,rfl⟩ := hy
    rw [write_on he]
    exact (e j).out_lt (fun h => hx ⟨j,h⟩) h _
  rw [write_off p hy]
  exact h

theorem write_onto (he : Separated e) (p : α → Line) : Function.Surjective (write e p) := by
  intro x
  by_cases h : Hit e x
  · obtain ⟨i,a,rfl⟩ := h
    exact ⟨e i ((p i).symm a), by rw [write_on he,OrderIso.apply_symm_apply]⟩
  exact ⟨x, write_off p h⟩

def paste (he : Separated e) (p : α → Line) : Line :=
  StrictMono.orderIsoOfSurjective _ (write_strict he p) (write_onto he p)

theorem paste_on (he : Separated e) (p : α → Line) (i : α) (x : ℝ) :
    paste he p (e i x) = e i (p i x) := write_on he p i x

theorem paste_off (he : Separated e) (p : α → Line) {x : ℝ} (hx : ¬ Hit e x) :
    paste he p x = x := write_off p hx

end
end K2180.Recursion
