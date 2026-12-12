import K2180.Compact
import K2180.Restrict

/-! Finite prescriptions on one widely separated family. Static words
may be different upstairs, but copy exactly between equal windows. -/
namespace K2180.Windows
open Local Arena Transport Set
open K2179.Localized (Site chart Placed Supported region chart_injective Separated)
open K2179.Recurrence K2179.Selectors
noncomputable section
variable {A : Base.Alphabet} {T C : Sites} {p q : Site} {l r : ℝ}

theorem bounded (m : Model A) (x : ℝ) : |m.π x - x| ≤ 1 := by
  have z := m.grid (0,false) 0
  simp [chart] at z
  have fix (n : ℤ) : m.π n = n := by
    have h := m.grid (n,true) 0
    simp only [chart,ite_true,add_zero] at h
    linarith
  have h := m.above_base.2.1 (Int.floor_le x)
  have h' := m.above_base.2.1 (Int.lt_floor_add_one x).le
  rw [fix] at h
  have t := fix (⌊x⌋+1)
  push_cast at t
  rw [t] at h'
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x],by linarith [Int.floor_le x]⟩

def Correspond (m : Model A) (l r : ℝ) (p q : Site) (x y : ℝ) : Prop :=
  ∃ t : ℝ, m.π t ∈ Ioo l r ∧ chart p t = x ∧ chart q t = y

variable {m : Model A}

theorem exact_region (sep : Separated T.T (Ioo l r)) {J : Set ℝ} (sub : J ⊆ Ioo l r)
    (hp : p ∈ T.T) {x : ℝ} (hx : m.π x ∈ Ioo l r) :
    m.π (chart p x) ∈ region T.T J ↔ m.π x ∈ J := by
  rw [m.grid]
  constructor
  · rintro ⟨q,hq,y,hy,e⟩
    have he := sep q hq p hp y (sub hy) _ hx e
    subst q
    exact chart_injective p e ▸ hy
  exact fun h => ⟨p,hp,_,h,rfl⟩

theorem coincide (sep : Separated T.T (Ioo l r)) {J : Set ℝ} (sub : J ⊆ Ioo l r)
    (hp : p ∈ T.T) (hq : q ∈ T.T) :
    Matches (Correspond m l r p q) (m.π ⁻¹' region T.T J) := by
  rintro _ _ ⟨t,ht,rfl,rfl⟩
  exact (exact_region sep sub hp ht).trans (exact_region sep sub hq ht).symm

abbrev Code (A : Base.Alphabet) := FreeGroup (K2179.Recurrence.Window A.r × Bool)

def Repeat (m : Model A) (T : Sites) (l r : ℝ) (F : Line) :=
  ∃ n : ℕ, ∀ p q : T.T, label n p = label n q → Compatible (Correspond m l r p q) F

theorem repeat_code {u : Code A} (h : Stays (FreeGroup.lift A.B) T.T l r u) :
    Repeat m T l r (FreeGroup.lift (m.s ∘ staticIndex A) u) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨n,hn⟩ := (law m u).windows (|l| + |r| + 2)
  let F := FreeGroup.lift (m.s ∘ staticIndex A) u
  refine ⟨n,?_⟩
  intro p q he
  rintro _ _ ⟨t,ht,rfl,rfl⟩
  have hb : |t| ≤ |l| + |r| + 2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (bounded m t)
    exact abs_le.mpr ⟨by linarith [ht.1,neg_le_abs l,abs_nonneg r],
      by linarith [ht.2,le_abs_self r,abs_nonneg l]⟩
  have hc : m.π (coord p (F (chart p t))) = f (m.π t) := by
    apply chart_injective p
    rw [← m.grid,in_out]
    exact ((static m).semi u _).trans (by rw [m.grid,hf.inside _ p.property _ ht])
  refine ⟨coord p (F (chart p t)),hc.symm ▸ hf.supp.maps ht,in_out _ _,?_⟩
  exact (congrArg (chart q) (copy hn he t hb)).trans (in_out _ _)

theorem repeat_inv {u : Code A} (h : Stays (FreeGroup.lift A.B) T.T l r u) :
    Repeat m T l r (FreeGroup.lift (m.s ∘ staticIndex A) u)⁻¹ := by
  rw [← map_inv]
  exact repeat_code h.inv

theorem repeat_finite {ι : Type} [Finite ι] {F : ι → Line}
    (h : ∀ i, Repeat m T l r (F i)) :
    ∃ n : ℕ, ∀ p q : T.T, label n p = label n q →
      ∀ i, Compatible (Correspond m l r p q) (F i) := by
  unfold Repeat at h
  choose n hn using h
  obtain ⟨k,hk⟩ := (finite_range n).bddAbove
  exact ⟨k,fun p q e i => hn i p q (word_shrink e (hk (mem_range_self i)))⟩

#print axioms repeat_code
end
end K2180.Windows
