import K2180.InflationStreams

/-! Completing a dense chain on the actual real line, with a monotone
collapse and coherent extensions of both increasing and decreasing maps. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation

open Set Function

variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

def Hits (f : X → ℝ) : Prop := ∀ a b : ℝ, a < b → ∃ x, a < f x ∧ f x < b

structure Chart (X : Type) [LinearOrder X] where
  e : X → ℝ
  strict : StrictMono e
  hits : Hits e

theorem rat_hits : Hits ((↑) : ℚ → ℝ) := by
  intro a b h
  exact exists_rat_btwn h

theorem chart_exists (X : Type) [LinearOrder X] [Countable X] [DenselyOrdered X]
    [NoMinOrder X] [NoMaxOrder X] [Nonempty X] : Nonempty (Chart X) := by
  obtain ⟨i⟩ := Order.iso_of_countable_dense X ℚ
  refine ⟨⟨fun x => i x,fun x y h => by dsimp; exact_mod_cast i.strictMono h,?_⟩⟩
  intro a b hab
  obtain ⟨q,hq⟩ := rat_hits a b hab
  exact ⟨i.symm q,by simpa using hq⟩

theorem Hits.dense {f : X → ℝ} (h : Hits f) : DenseRange f := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨s,l,r⟩ := h x (x+ε) (by linarith)
  exact ⟨f s,⟨s,rfl⟩,by rw [Real.dist_eq,abs_of_neg (by linarith : x-f s < 0)]; linarith⟩

theorem Hits.cont {f : ℝ → ℝ} (h : Hits f) (m : Monotone f) : Continuous f := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  rw [and_comm]
  constructor
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    change f x < a at hx
    obtain ⟨y,l,r⟩ := h _ _ hx
    exact ⟨Iio y, fun t ht => (m (show t ≤ y from le_of_lt ht)).trans_lt r,
      isOpen_Iio,lt_of_not_ge (fun e => l.not_ge (m e))⟩
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    change a < f x at hx
    obtain ⟨y,l,r⟩ := h _ _ hx
    exact ⟨Ioi y,fun t ht => l.trans_le (m (show y ≤ t from le_of_lt ht)),
      isOpen_Ioi,lt_of_not_ge (fun e => r.not_ge (m e))⟩

theorem Hits.onto {f : ℝ → ℝ} (h : Hits f) (m : Monotone f) : Surjective f := by
  intro a
  obtain ⟨x,_,l⟩ := h (a-1) a (by linarith)
  obtain ⟨y,r,_⟩ := h a (a+1) (by linarith)
  have xy : x ≤ y := le_of_not_gt fun bad => (l.trans r).not_ge (m bad.le)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc xy (h.cont m).continuousOn
    (show a ∈ Icc (f x) (f y) from ⟨l.le,r.le⟩)
  exact ⟨z,hz⟩

namespace Chart

variable (C : Chart X)

theorem ext {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (C.e x) = g (C.e x)) : f = g :=
  C.hits.dense.equalizer hf hg (funext h)

/-- Two continuous maps agreeing on the dense samples of an open set
agree everywhere on that open set, including any entire collapsed fiber in it. -/
theorem local_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {U : Set ℝ} (ho : IsOpen U) (h : ∀ x, C.e x ∈ U → f (C.e x) = g (C.e x)) :
    EqOn f g U := by
  intro t ht
  by_contra bad
  have he : IsOpen {z | f z ≠ g z} := (isClosed_eq hf hg).isOpen_compl
  obtain ⟨_,⟨hx,hne⟩,x,rfl⟩ := mem_closure_iff.1 (C.hits.dense t) _ (ho.inter he) ⟨ht,bad⟩
  exact hne (h x hx)

variable (f : X → ℝ)
def lower (u : ℝ) := f '' {x | C.e x ≤ u}
def fill (u : ℝ) : ℝ := sSup (C.lower f u)

theorem lower_ne (u : ℝ) : (C.lower f u).Nonempty := by
  obtain ⟨x,_,r⟩ := C.hits (u-1) u (by linarith)
  exact ⟨f x,x,r.le,rfl⟩

theorem lower_bdd (hf : Monotone f) (u : ℝ) : BddAbove (C.lower f u) := by
  obtain ⟨x,l,_⟩ := C.hits u (u+1) (by linarith)
  refine ⟨f x,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hf (C.strict.le_iff_le.mp (le_trans hy l.le))

theorem fill_mono (hf : Monotone f) : Monotone (C.fill f) := by
  intro u v huv
  apply csSup_le (C.lower_ne f u)
  rintro _ ⟨x,hx,rfl⟩
  exact le_csSup (C.lower_bdd f hf v) ⟨x,le_trans hx huv,rfl⟩

theorem fill_sample (hf : Monotone f) (x : X) : C.fill f (C.e x) = f x := by
  apply le_antisymm
  · apply csSup_le (C.lower_ne f _)
    rintro _ ⟨y,hy,rfl⟩
    exact hf (C.strict.le_iff_le.mp hy)
  · exact le_csSup (C.lower_bdd f hf _) ⟨x,le_refl (C.e x),rfl⟩

theorem fill_hits (hf : Monotone f) (hd : Hits f) : Hits (C.fill f) := by
  intro a b hab
  obtain ⟨x,hx⟩ := hd a b hab
  exact ⟨C.e x,by rwa [C.fill_sample f hf]⟩

theorem fill_strict (hf : StrictMono f) : StrictMono (C.fill f) := by
  intro a b hab
  obtain ⟨x,l,r⟩ := C.hits _ _ hab
  obtain ⟨y,l',r'⟩ := C.hits _ _ r
  have hs : C.fill f (C.e x) < C.fill f (C.e y) := by
    rw [C.fill_sample f hf.monotone,C.fill_sample f hf.monotone]
    exact hf (C.strict.lt_iff_lt.mp l')
  exact lt_of_le_of_lt (C.fill_mono f hf.monotone l.le)
    (hs.trans_le (C.fill_mono f hf.monotone r'.le))

def complete (hf : StrictMono f) (hd : Hits f) : ℝ ≃o ℝ :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ (C.fill_strict f hf))
    ((C.fill_hits f hf.monotone hd).onto (C.fill_mono f hf.monotone))

theorem complete_sample (hf : StrictMono f) (hd : Hits f) (x : X) :
    C.complete f hf hd (C.e x) = f x := C.fill_sample f hf.monotone x

theorem collapse (hf : Monotone f) (hd : Hits f) :
    Monotone (C.fill f) ∧ Surjective (C.fill f) ∧ Continuous (C.fill f) :=
  let hit := C.fill_hits f hf hd
  let mono := C.fill_mono f hf
  ⟨mono, hit.onto mono, hit.cont mono⟩

theorem lift_exists (u : X ≃ X) (hu : StrictMono u ∨ StrictAnti u) :
    ∃ v : Equiv.Perm ℝ, (StrictMono v ∨ StrictAnti v) ∧ Continuous v ∧
    ∀ x, v (C.e x) = C.e (u x) := by
  rcases hu with hp|hn
  · let g := fun x => C.e (u x)
    have hm : StrictMono g := C.strict.comp hp
    have hd : Hits g := by
      intro a b hab
      obtain ⟨t,ht⟩ := C.hits _ _ hab
      exact ⟨u.symm t,by simpa [g] using ht⟩
    exact ⟨(C.complete g hm hd).toEquiv,Or.inl (C.complete g hm hd).strictMono,
      (C.complete g hm hd).continuous,C.complete_sample g hm hd⟩
  · let g := fun x => -C.e (u x)
    have hm : StrictMono g := fun _ _ h => neg_lt_neg (C.strict (hn h))
    have hd : Hits g := by
      intro a b hab
      obtain ⟨t,l,r⟩ := C.hits _ _ (neg_lt_neg hab)
      exact ⟨u.symm t,by simp only [g, Equiv.apply_symm_apply]; constructor <;> linarith⟩
    let F := C.complete g hm hd
    let v : Equiv.Perm ℝ := F.toEquiv.trans (Equiv.neg ℝ)
    refine ⟨v,Or.inr (show StrictAnti (fun x => -F x) from
      fun _ _ h => neg_lt_neg (F.strictMono h)),F.continuous.neg,fun x => ?_⟩
    change -C.complete g hm hd (C.e x) = _
    rw [complete_sample]; exact neg_neg _

end Chart
#print axioms Chart.lift_exists
#print axioms Chart.collapse
end K2180.Inflation
