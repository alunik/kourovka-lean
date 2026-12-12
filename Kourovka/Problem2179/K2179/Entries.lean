import K2179.ParentChart
import K2179.Patch
import K2179.Clipped
import K2179.Buffer

/-! Local data at a representative parent. On the test line we may put
the same regular controller parameter at every other selected position.
The comparison theorem will transfer these traces to arbitrary data
agreeing only at this parent's two distinguished children. -/
namespace K2179.Stages
open K2179.Spacing K2179.Units K2179.Letters K2179.Recurrence
open K2179.Insert (Pair Valid X)
open K2179.Localized (chart)
noncomputable section
open Classical

structure Entry (b : Supply) where
  H : Supply → Pair → Pair
  W : Supply → List Letter
  code : Supply → Sep.Word
  valid : ∀ z q, Valid q → Valid (H z q)
  clip : ∀ z q (hq : Valid q),
    Sep.Reads (run (W z) hq) (code z) (code z) (H z q false)
  independent : Buffer.Independent H b

def entries {τ : Type} {b : Supply} (E : τ → Entry b) : Targets τ Supply :=
  Buffer.targets b (fun t => (E t).H) (fun t => (E t).W) (fun t => (E t).code)
    (fun t => (E t).code) (fun t => (E t).valid) (fun t => (E t).clip)
    (fun t => (E t).independent)

def total (f : Pair) : Parameter := if h : Valid f then ⟨f,h⟩ else Units.empty

theorem total_eq {q : Pair} (h : Valid q) : total q = ⟨q,h⟩ := dite_eq_left h

variable {A : Alphabet} {G : Grid} {g : K2179.Word A.d} {p : A.Prepared G g}
  {L : Selection p.P (p.D : ℝ)} {k : ℕ} {z : ℝ} {T : L.Types k z} {N : ℕ} {J : Line}

def sample (j : L.ParentId) (c : Supply) (f : Parameter) (i : L.Index) : Parameter :=
  if i = (j,false) then f else c.val

def trial (j : L.ParentId) (c : Supply) (f : Parameter) : Values :=
  L.write p.q (sample (p := p) j c f)

theorem sample_unit (j : L.ParentId) (c : Supply) (n : ℤ) :
    Clipped.UnitData G (ternary j.val) (trial (p := p) j c) n := by
  by_cases h : ∃ i, L.centre i = G.tile n
  · obtain ⟨i,hi⟩ := h
    by_cases e : i = (j,false)
    · subst i
      refine Or.inl ⟨?_,?_⟩
      · rw [p.tiling.direction,← hi,L.aligned]
      · intro f
        rw [trial,← hi,L.write_on,sample,ite_eq_left rfl]
    · refine Or.inr ⟨c.val,c.property,?_⟩
      intro f
      rw [trial,← hi,L.write_on,sample,ite_eq_right e]
  · exact Or.inr ⟨_,Clipped.tame_of_F (p.finite (G.tile n)),
      fun _ => L.write_off _ _ _ h⟩

def residual (p : A.Prepared G g) (L : Selection p.P (p.D : ℝ))
    (N : ℕ) (J : Line) (s : L.Index → Parameter) :=
  Barriers.corrected J (Barriers.eval (L.letters A G p.q s) g) N

def point (j : L.ParentId) (x : X) : ℝ :=
  chart (L.anchor j) (L.localChart j (Split.value x))

theorem entry_of_read (j : L.ParentId) (b : Supply)
    (h : ∀ c : Supply, ∃ W : List Letter, ∀ f : Parameter, ∃ r : Parameter,
      Sep.Reads (run W f.property) (Stretch.mark (ternary j.val))
        (Stretch.mark (ternary j.val)) (r.val false) ∧
      ∀ x, point (p := p) j (r.val false x) =
        residual p L N J (sample (p := p) j c f) (point (p := p) j x)) :
    ∃ E : Entry b, ∀ c (f : Parameter) x, point (p := p) j (E.H c f.val false x) =
      residual p L N J (sample (p := p) j c f) (point (p := p) j x) := by
  choose W hw using h
  choose r hr ha using hw
  let F := fun c q => (r c (total q)).val
  have hv : ∀ c q, Valid q → Valid (F c q) := fun _ _ _ => (r _ _).property
  have hi : Buffer.Independent F b := by
    let κ := fun y => chart (L.anchor j) (L.localChart j y)
    apply Buffer.insulated (Spacing.prepared p L) b hv (j,false)
      (fun c q => sample (p := p) j c (total q)) _ _ J N κ κ
      ((L.chart_inj j).comp (L.localChart j).injective)
    · intro c q _ x
      exact ha c (total q) x
    · intro c q _
      simp [sample]
    · intro c q t _ _ i e
      simp [sample,e]
  refine ⟨⟨F,W,fun _ => Stretch.mark (ternary j.val),hv,?_,hi⟩,?_⟩
  · intro c q hq
    simp only [F,total_eq hq]
    exact hr c ⟨q,hq⟩
  · intro c f x
    simp only [F,total_eq f.property]
    exact ha c f x

theorem tile_entry (d : Patch.Spec p L T N J) (j : L.ParentId) (b : Supply) :
    ∃ E : Entry b, ∀ c (f : Parameter) x, point (p := p) j (E.H c f.val false x) =
      residual p L N J (sample (p := p) j c f) (point (p := p) j x) := by
  apply entry_of_read
  intro c
  have hd := Clipped.on_tile A g N (L.tree j) (L.origin j) p.radius_pos.le (sample_unit (p := p) j c)
    (fun f y _ => (Spacing.prepared p L).trace (sample (p := p) j c f) y) d.global
  have e : ∀ f, Barriers.corrected J
        (Barriers.eval (A.signed G (trial (p := p) j c f)) g) N (L.origin j) = L.origin j ∧
      Barriers.corrected J (Barriers.eval (A.signed G (trial (p := p) j c f)) g) N
        (Clipped.top (L.tree j) (L.origin j)) = Clipped.top (L.tree j) (L.origin j) := by
    intro f
    rw [L.origin_eq, Clipped.top, L.end_eq]
    exact ⟨d.corrected_fixed (sample (p := p) j c f) ⟨_,(L.next j).1⟩,
      d.corrected_fixed (sample (p := p) j c f) ⟨_,(L.next j).2.1⟩⟩
  obtain ⟨W,hW⟩ := hd e
  refine ⟨W,?_⟩
  intro f
  obtain ⟨r,hr,h⟩ := hW f
  refine ⟨r,hr,fun x => ?_⟩
  rw [point,point,L.local_read,L.local_read]
  exact h x

#print axioms sample_unit
#print axioms entry_of_read
#print axioms tile_entry
end
end K2179.Stages
