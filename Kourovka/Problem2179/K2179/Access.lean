import K2179.Words
import K2179.Stretch

/-!
# Fixed controller scripts

Each action needs three entries, corresponding to the two shifts and the
transport. Their binary addresses and the words reading them are fixed
before the requested Thompson maps are chosen. All entries are stored in a
single finite-state parameter with dense prefix patches.
-/

namespace K2179.Words

abbrev Supply := {q : Units.Parameter //
  Sep.FiniteState (q.val false) ∧ Sep.DensePatches (q.val false)}

end K2179.Words

namespace K2179.Access

open K2179.Words K2179.Stages K2179.DyadicPL K2179.Recurrence K2179.LocalRules
open K2179.Localized (Site Separated)
open K2179.Insert (X OnBox parallel S put)
open K2179.Units (Parameter)

noncomputable section

variable {l r a b : ℝ} {u v w T : Line} {C : Set Site} {n : ℕ}

/-- A dyadic PL unit chart whose closed image lies inside the working window. -/
structure Inside (l r : ℝ) (u : Line) : Prop where
  pl : PL u 0 1
  left : l < u 0
  right : u 1 < r

theorem Inside.of_chart (h : Chart u 0 1 a b) (hl : l < a) (hr : b < r) :
    Inside l r u := ⟨h.pl, by rwa [h.left], by rwa [h.right]⟩

theorem Inside.chart (h : Inside l r u) : Chart u 0 1 (u 0) (u 1) := ⟨h.pl, rfl, rfl⟩

theorem Inside.maps (h : Inside l r u) : Set.MapsTo u (Set.Icc 0 1) (Set.Ioo l r) :=
  fun _ hx => ⟨h.left.trans_le (u.monotone hx.1), (u.monotone hx.2).trans_lt h.right⟩

def address (p : Sep.Word) : Line := Stretch.affine (-(p.length : ℤ)) (Split.origin p)

theorem address_apply (p : Sep.Word) (x : ℝ) :
    address p x = Split.origin p + Split.scale p * x := by
  rw [scale_zpow, add_comm]
  rfl

theorem address_value (p : Sep.Word) (x : X) :
    address p (Split.value x) = Split.value (put p x) := by
  rw [address_apply, Split.value_put]

theorem address_unit (p : Sep.Word) : Set.MapsTo (address p) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  obtain ⟨y, rfl⟩ := Split.value_onto hx
  rw [address_value]
  exact Split.value_bounds _

theorem Inside.sub (h : Inside l r u) (p : Sep.Word) : Inside l r (u * address p) := by
  have h₀ := address_unit p (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have h₁ := address_unit p (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  have hA : PL (address p) 0 1 := Stretch.affine_global _ (Split.origin_mem p) _ _
  exact ⟨(h.pl.restrict h₀.1 h₁.2).comp hA, (h.maps h₀).1, (h.maps h₁).2⟩

theorem coordinate_address (C : Set Site) (u : Line) (p : Sep.Word) (i : C) (x : X) :
    coordinate C (u * address p) (i,x) = coordinate C u (i,put p x) := by
  change Localized.chart i.val (u (address p (Split.value x))) =
    Localized.chart i.val (u (Split.value (put p x)))
  rw [address_value]

theorem coordinate_box (C : Set Site) (u : Line) (p : Sep.Word) :
    coordinate C (u * address p) = Readout.box p (coordinate C u) := by
  funext y
  rcases y with ⟨i,x⟩
  simp only [coordinate_address, Readout.box, Bridge.front_eq]

/-- The moving letter reads the same controller at all selected sites. -/
def Reads (C : Set Site) (u v : Line) (z : Parameter) (f : Line) : Prop :=
  ∀ (i : C) x, f (coordinate C u (i,x)) = coordinate C v (i,z.val false x)

def Represents (C : Set Site) (T : Line) (h : Rotations.F) (y : Line) : Prop :=
  OnBox y.toEquiv (coordinate C T) (parallel (fun _ => h.val))

def Encodes (C : Set Site) (T : Line) (h : Slot Rotations.F) (m : Slot Line) : Prop :=
  Represents C T h.inputShift m.inputShift ∧ Represents C T h.outputShift m.outputShift ∧
    Represents C T h.move m.move

def FixedSlot (A : Alphabet) (p : Slot (Word A.d)) : Prop :=
  Fixed A p.inputShift ∧ Fixed A p.outputShift ∧ Fixed A p.move

def FixedScript (A : Alphabet) (p : Script A.d) : Prop :=
  FixedSlot A p.inputShift ∧ FixedSlot A p.outputShift ∧ FixedSlot A p.move

def Stores (z : Parameter) (p : Sep.Word) (h : Rotations.F) : Prop :=
  ∀ x, z.val false (put p x) = put p (Insert.stack (Frozen.thompsonPair h.property) false x)

theorem slot (A : Alphabet) (hw : WindowRule ternary n C) (sep : Separated C (Set.Ioo l r))
    (hu : Inside l r u) (hv : Inside l r v) (ht : Inside l r T) (p : Sep.Word) :
    ∃ a : Slot (Word A.d), FixedSlot A a ∧
      ∀ (z : Parameter) (h : Rotations.F), Stores z p h →
        ∀ s, Agrees A s → Reads C u v z (s (A.index none)) →
          ∀ y, Represents C T h y → Readout.Supplied s (A.index none) a y := by
  have hi := hu.sub p
  have ho := hv.sub p
  have first := ho.sub [true,false]
  obtain ⟨i, fi, ei⟩ := shift_in A hw hi.chart hi.left hi.right sep
  obtain ⟨o, fo, eo⟩ := shift_in A hw ho.chart ho.left ho.right sep
  obtain ⟨m, fm, em⟩ := move_word A hw first.chart ht.chart
    first.left first.right ht.left ht.right sep
  refine ⟨⟨i,o,m⟩, ⟨fi,fo,fm⟩, ?_⟩
  intro z h hz s hs hr y hy
  refine ⟨C, coordinate C (u * address p), coordinate C (v * address p),
    fun _ => Frozen.thompsonPair h.property, fun _ => Frozen.thompson_valid h.property,
    ei s hs, eo s hs, ?_, ?_⟩
  · have he : (fun x : C × X => eval s m
        (coordinate C (v * address p) (x.1,put [true,false] x.2))) = coordinate C T := by
      funext x
      rcases x with ⟨t,x⟩
      have hm := em s hs (t,x)
      rwa [coordinate_address] at hm
    change OnBox y.toEquiv (fun x : C × X => eval s m
      (coordinate C (v * address p) (x.1,put [true,false] x.2)))
      (parallel (fun _ => Insert.perm (Frozen.thompson_valid h.property)))
    rw [he]
    have hp : Insert.perm (Frozen.thompson_valid h.property) = h.val :=
      Equiv.ext fun _ => rfl
    rw [hp]
    exact hy
  · intro t x
    rw [coordinate_address, hr t, hz, coordinate_address]

/-! ## Simultaneous storage and fixed scripts -/

theorem codes (ι : Type) [Finite ι] :
    ∃ d : ι → Sep.Word, Insert.Sep d ∧ ∀ i, 0 < (d i).length := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨fun i => Insert.addresses (e i).val, ?_, ?_⟩
  · exact fun i j x y he => e.injective (Fin.ext (Insert.addresses_sep _ _ x y he))
  · intro i
    change 0 < (Insert.addresses (e i).val).length
    cases (e i).val <;> simp [Insert.addresses]

def entry (h : Rotations.F) : Letters.Letter :=
  ⟨fun q => Insert.stack ((Frozen.thompson h.property).F q),
    (Frozen.thompson h.property).ok.stack⟩

theorem store {ι : Type} [Finite ι] {d : ι → Sep.Word} (hd : Insert.Sep d)
    (h : ι → Rotations.F) :
    ∃ z : Supply, ∀ i, Stores z.val (d i) (h i) := by
  let L := Frozen.collect hd (fun i => entry (h i))
  let q : Parameter := ⟨L.F Insert.blank, L.ok.family.valid _ Insert.blank_valid⟩
  have hf : Sep.FiniteState (q.val false) := (L.ok.rational false).1
  have hdense : Sep.DensePatches (q.val false) :=
    (Postcompose.dense_iff _ false).mpr (L.ok.family.patches false)
  refine ⟨⟨q, hf, hdense⟩, ?_⟩
  intro i x
  have he := Frozen.collect_in hd (fun i => entry (h i)) Insert.blank false i x
  rw [Bridge.front_eq, Bridge.front_eq] at he
  exact he

def pick {α : Type} (x : Slot α) : Option Bool → α
  | none => x.inputShift
  | some false => x.outputShift
  | some true => x.move

/-- The entire family of scripts is fixed before the desired triple of
Thompson actions at each index is supplied. The single parameter z is
chosen before the tuple or a realization of the requested moves. -/
theorem scripts (A : Alphabet) (τ : Type) [Finite τ] (hw : WindowRule ternary n C)
    (sep : Separated C (Set.Ioo l r)) (hu : Inside l r u) (hv : Inside l r v)
    (ht : Inside l r T) :
    ∃ p : τ → Script A.d, (∀ t, FixedScript A (p t)) ∧
      ∀ h : τ → Slot Rotations.F, ∃ z : Supply, ∀ s, Agrees A s →
        Reads C u v z.val (s (A.index none)) →
        ∀ t m, Encodes C T (h t) m → Readout.Access s (A.index none) (p t) m := by
  obtain ⟨d, hd, _⟩ := codes (τ × Option Bool)
  choose words fixed valid using fun i => slot A hw sep hu hv ht (d i)
  let p : τ → Script A.d := fun t =>
    ⟨words (t,none), words (t,some false), words (t,some true)⟩
  refine ⟨p, fun t => ⟨fixed _, fixed _, fixed _⟩, ?_⟩
  intro h
  obtain ⟨z, hz⟩ := store hd (fun i => pick (h i.1) i.2)
  refine ⟨z, ?_⟩
  intro s hs hr t m hm
  exact ⟨valid (t,none) z.val _ (hz _) s hs hr _ hm.1,
    valid (t,some false) z.val _ (hz _) s hs hr _ hm.2.1,
    valid (t,some true) z.val _ (hz _) s hs hr _ hm.2.2⟩

#print axioms slot
#print axioms store
#print axioms scripts

end
end K2179.Access
