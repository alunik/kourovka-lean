import K2180.GenericAction

/-! Localized traces. Only the actual letter paths starting in protected
fibers are specified. Other regions can include freely changed controllers. -/
noncomputable section
namespace K2180.Generic.Fibers

open Set Correction History

variable {I : Type} {d : ℕ} (L : Fibers I d)

/-- The allowed controller q can be different on each complete word orbit. -/
def Along (s : Tuple d) (w : Word d) (W : Set I) (H : I → ℤ) (q : I → Line) : Prop :=
  ∀ i ∈ W, ∀ a u v, w = u ++ a :: v → ∀ y,
    signed s a (L.box (L.walk v i) y) =
      L.box (L.turn a (L.walk v i)) ((q i ^ (H (L.turn a (L.walk v i)) - H (L.walk v i))) y)

def restricted (W : Set I) : Family W ℝ where
  chart i := L.box i.val
  inj i := (L.box i.val).inj
  disj := by
    intro i j hij
    exact (Recursion.Separated.iff_disjoint.mp L.sep) (fun he => hij (Subtype.ext he))
  open_box i := (L.box i.val).open_range

def protectedPerm (w : Word d) (W : Set I) (hinv : ∀ i, L.walk w i ∈ W ↔ i ∈ W) :
    Equiv.Perm W where
  toFun i := ⟨L.walk w i.val,(hinv _).mpr i.property⟩
  invFun i := ⟨(L.walk w).symm i.val, (hinv _).mp (by rw [Equiv.apply_symm_apply]; exact i.2)⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply ..)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply ..)

def D (M : Letter d → Set I) (a : Letter d) : Set ℝ :=
  {z | ∃ j ∈ M a, ∃ t, L.box j t = z}

def Shields (w : Word d) (W : Set I) (M : Letter d → Set I) : Prop :=
  ∀ a u v, w = u ++ a :: v → ∀ i, L.walk v i ∈ M a → i ∈ W

variable {L} {s t : Tuple d} {w : Word d} {H : I → ℤ} {q : I → Line}
  {W : Set I} {M : Letter d → Set I}

theorem Along.suffix (h : L.Along s w W H q) (i : I) (hi : i ∈ W)
    (u v : Word d) (he : w = u ++ v) (y : ℝ) :
    run (signed s) v (L.box i y) =
      L.box (L.walk v i) ((q i ^ (H (L.walk v i) - H i)) y) := by
  induction v generalizing u with
  | nil =>
    change L.box i y = L.box i ((q i ^ (H i - H i)) y)
    rw [sub_self,zpow_zero]
    rfl
  | cons a v ih =>
    change signed s a (run (signed s) v (L.box i y)) = _
    rw [ih (u ++ [a]) (by simpa using he), h i hi a u v he]
    change L.box (L.turn a (L.walk v i))
      (((q i ^ (H (L.turn a (L.walk v i)) - H (L.walk v i))) *
        q i ^ (H (L.walk v i) - H i)) y) = _
    rw [← zpow_add, sub_add_sub_cancel]
    rfl

lemma read_split (s : Tuple d) (D' : Letter d → Set ℝ) {z : ℝ}
    (hz : z ∈ reads (signed s) D' w) :
    ∃ a u v, w = u ++ a :: v ∧ run (signed s) v z ∈ D' a := by
  induction w with
  | nil => exact False.elim hz
  | cons b w ih =>
    rcases hz with h|h
    · obtain ⟨a,u,v,rfl,hv⟩ := ih h
      exact ⟨a,b::u,v,rfl,hv⟩
    · exact ⟨b,[],w,rfl,h⟩

/-- Invert the prefix before a first visit. No assumption on the other
input points, or on the controllers away from this trace, is used. -/
theorem Along.confined (h : L.Along s w W H q) (hm : L.Shields w W M) :
    reads (signed s) (L.D M) w ⊆ (L.restricted W).active := by
  intro z hz
  obtain ⟨a,u,v,he,j,hj,r,hz'⟩ := read_split s (L.D M) hz
  obtain ⟨i,rfl⟩ := (L.walk v).surjective j
  have hi := hm a u v he i hj
  obtain ⟨y,rfl⟩ := (q i ^ (H (L.walk v i) - H i)).surjective r
  have eq := (run (signed s) v).injective
    ((h.suffix i hi (u ++ [a]) v (by simpa using he) y).trans hz')
  rw [← eq]
  exact (L.restricted W).mem ⟨i,hi⟩ y

theorem Along.word (h : L.Along s w W H q)
    (hinv : ∀ i, L.walk w i ∈ W ↔ i ∈ W) :
    (L.restricted W).Follows (eval s w) (L.protectedPerm w W hinv)
      (fun i => q i.val ^ (H (L.walk w i.val) - H i.val)) := by
  intro i u
  rw [apply_eval]
  exact h.suffix i.1 i.2 [] w rfl u

end K2180.Generic.Fibers
