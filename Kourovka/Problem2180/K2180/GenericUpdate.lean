import K2180.GenericLocal

/-! Work directly with the port operation on one generator. The restored word
is tested on the actual open fibers, and the update is a value of History.Update. -/
noncomputable section
namespace K2180.Generic.Fibers

open Set Ports History Correction

variable {I α T : Type} {d : ℕ} {L : Fibers I d} {W : Set I} {H : I → ℤ}
  {w k c : Word d} {s t : Tuple d} {q q' : I → Line} {M : Letter d → Set I}

/-- The open support bound for a forward or inverse use of a changed generator. -/
def portSet (B : Copies α T) (a : Fin d) (b : Letter d) : Set ℝ :=
  {z | b.1 = a ∧ if b.2 then Recursion.Hit B.input z else Recursion.Hit B.output z}

def replace (s : Tuple d) (a : Fin d) (B : Copies α T) (p p' : T → Line) : Tuple d :=
  Function.update s a (modify B (s a) p p')

theorem replace_fixed {B : Copies α T} {a : Fin d} {p : T → Line}
    (h : Carries B (s a) p) (p' : T → Line) (b : Letter d) (z : ℝ)
    (hz : z ∉ portSet B a b) : signed (replace s a B p p') b z = signed s b z := by
  rcases b with ⟨b,r⟩
  by_cases hb : b = a
  · subst b
    cases r with
    | false =>
      have hh : ¬ Recursion.Hit B.output z := fun h' => hz ⟨rfl,h'⟩
      simpa [signed,replace] using h.inv_off p' hh
    | true =>
      have hh : ¬ Recursion.Hit B.input z := fun h' => hz ⟨rfl,h'⟩
      simpa [signed,replace] using h.off p' hh
  · simp [signed,replace,hb]

def write (L : Fibers I d) (W : Set I) (p : W → Line) : Line :=
  Recursion.paste (e := fun i : W => L.box i.1)
    (fun _ _ _ _ e => Subtype.ext (L.sep e)) p

theorem write_on (L : Fibers I d) (W : Set I) (p : W → Line) (i : W) (y : ℝ) :
    L.write W p (L.box i.val y) = L.box i.val (p i y) :=
  Recursion.paste_on (e := fun i : W => L.box i.1) _ _ i y

theorem write_off (L : Fibers I d) (W : Set I) (p : W → Line) (z : ℝ)
    (hz : z ∉ (L.restricted W).active) : L.write W p z = z := by
  unfold write
  apply Recursion.paste_off
  rintro ⟨i,y,e⟩
  exact hz (mem_iUnion.mpr ⟨i, y, e⟩)

def pow (H : I → ℤ) (q : I → Line) (i : W) : Line := q i.val ^ H i.val

def ratio (H : I → ℤ) (q q' : I → Line) (i : W) : Line :=
  pow H q' i * (pow H q i)⁻¹

lemma rewritten {old now : Line}
    (ho : (L.restricted W).Follows old 1 (pow H q))
    (he : now = L.write W (ratio H q q') * old) :
    (L.restricted W).Follows now 1 (pow H q') ∧
    ∀ z, z ∉ (L.restricted W).active → now z = old z := by
  subst now
  constructor
  · intro i y
    change L.write W (ratio H q q') (old ((L.restricted W).chart i y)) = _
    rw [ho]
    change L.write W (ratio H q q') (L.box i.val (pow H q i y)) =
      L.box i.val (pow H q' i y)
    rw [write_on L W _ i]
    change L.box i.val (pow H q' i ((pow H q i).symm (pow H q i y))) = _
    rw [OrderIso.symm_apply_apply]
  · intro z hz
    exact write_off L W _ _ (mt ((L.restricted W).image_iff ho z).mp hz)

/-- No word-level update fields are assumed. The hypotheses are the two
port evaluations on the protected letter traces, the anchor and controller
values, the old repair readout and the newly installed left ratio. -/
def update {B : Copies α T} {a ref : Fin d} {p p' : T → Line} {s₀ : Tuple d}
    (h : Carries B (s a) p) (ht : t = replace s a B p p') (href : ref ≠ a)
    (mask : ∀ b, portSet B a b ⊆ L.D M b) (guard : L.Shields w W M)
    (inv : ∀ i, L.walk w i ∈ W ↔ i ∈ W)
    (aligned : ∀ i ∈ W, q' (L.walk w i) = q' i)
    (original : L.Along s₀ w W H (fun _ => 1))
    (old : L.Along s w W H q) (new : L.Along t w W H q')
    (anchor : eval s₀ w = eval s c * s ref * (eval s c)⁻¹)
    (controller : eval t c = eval s c)
    (readout : (L.restricted W).Follows (eval s k) 1 (pow H q))
    (revise : eval t k = L.write W (ratio H q q') * eval s k) :
    Update s t ref w k c where
  I := W
  F := L.restricted W
  σ := L.protectedPerm w W inv
  oldP := pow H q
  newP := pow H q'
  newQ i := q' i.val ^ (H (L.walk w i.val) - H i.val)
  D := L.D M
  fixed b z hz := by
    rw [ht]
    exact replace_fixed h p' b z (mt (@mask b z) hz)
  traced := old.confined guard
  reference := by simp [ht,replace,href]
  background := controller
  stable := (rewritten readout revise).2
  base := by
    rw [← anchor]
    simpa only [one_zpow] using original.word inv
  before := readout
  after := (rewritten readout revise).1
  word := new.word inv
  edges i := by
    change q' i.1 ^ (H (L.walk w i.1) - H i.1) * q' i.1 ^ H i.1 =
      q' (L.walk w i.1) ^ H (L.walk w i.1)
    rw [aligned i.1 i.2, ← zpow_add, sub_add_cancel]

end K2180.Generic.Fibers
