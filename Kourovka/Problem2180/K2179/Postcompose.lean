import K2179.Bridge

/-!
# Reattaching a fixed template to a signed family

The inverse component of the composite precomposes by the inverse template.
One uniform prefix patch on each inverse request of the original family
suffices for both directions. A first-bit test using a valid parameter lets
us pass from the inverse requests to forward output charts, and from larger
packing cylinders to the requests they contain.
-/

namespace K2179.Postcompose

open K2179.Sep K2179.Bridge

def pair (T : Bits ≃ₜ Bits) : Insert.Pair
  | false => T
  | true => T.symm

theorem earlier_asymm {x y : Bits} (h : Insert.Earlier x y) : ¬ Insert.Earlier y x := by
  obtain ⟨i, hxy, xi, yi⟩ := h
  rintro ⟨j, hyx, yj, xj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have e := hyx i hij
    rw [yi, xi] at e
    contradiction
  · rw [xi] at xj
    contradiction
  · have e := hxy j hji
    rw [xj, yj] at e
    contradiction

theorem earlier_total {x y : Bits} (hne : x ≠ y) :
    Insert.Earlier x y ∨ Insert.Earlier y x := by
  have ne := PiNat.apply_firstDiff_ne hne
  let i := PiNat.firstDiff x y
  have h : Insert.Agree i x y := fun _ hlt => PiNat.apply_eq_of_lt_firstDiff hlt
  change x i ≠ y i at ne
  cases hx : x i <;> cases hy : y i
  · exact (ne (hx.trans hy.symm)).elim
  · exact Or.inl ⟨i, h, hx, hy⟩
  · exact Or.inr ⟨i, h.symm, hy, hx⟩
  · exact (ne (hx.trans hy.symm)).elim

theorem symm_inc (T : Bits ≃ₜ Bits)
    (inc : ∀ x y, Insert.Earlier x y → Insert.Earlier (T x) (T y)) :
    ∀ x y, Insert.Earlier x y → Insert.Earlier (T.symm x) (T.symm y) := by
  intro x y h
  have hne : T.symm x ≠ T.symm y := by
    intro he
    have e := T.symm.injective he
    subst y
    exact earlier_asymm h h
  rcases earlier_total hne with hl | hr
  · exact hl
  · have he := inc _ _ hr
    rw [T.apply_symm_apply, T.apply_symm_apply] at he
    exact (earlier_asymm h he).elim

theorem continuous_agree {f : Bits → Bits} (hc : Continuous f) (x : Bits) (n : ℕ) :
    ∃ m, ∀ y, Insert.Agree m x y → Insert.Agree n (f x) (f y) := by
  choose k hk using finite_coordinate hc
  refine ⟨(Finset.range n).sup k, ?_⟩
  intro y hy i hi
  have he : k i ≤ (Finset.range n).sup k := Finset.le_sup (Finset.mem_range.mpr hi)
  exact hk i x y (fun j hj => hy j (lt_of_lt_of_le hj he))

theorem pair_valid (T : Bits ≃ₜ Bits)
    (inc : ∀ x y, Insert.Earlier x y → Insert.Earlier (T x) (T y)) :
    Insert.Valid (pair T) := by
  constructor
  · rintro (_ | _) x
    · exact T.symm_apply_apply x
    · exact T.apply_symm_apply x
  · rintro (_ | _)
    · exact continuous_agree T.continuous
    · exact continuous_agree T.symm.continuous
  · rintro (_ | _)
    · exact inc
    · exact symm_inc T inc

theorem dense_iff (f : Insert.Pair) (b : Bool) :
    DensePatches (f b) ↔ ∀ p, Insert.Patch f b p := by
  simp only [DensePatches, Patch, Insert.Patch, front_eq]

theorem compose_patches {f g : Insert.Pair} (hf : Insert.Patches f) (hg : Insert.Patches g) :
    Insert.Patches (Insert.compose f g) := by
  have d (a : Insert.Pair) (h : Insert.Patches a) (b : Bool) :=
    (dense_iff a b).mpr (h b)
  intro b
  apply (dense_iff _ _).mp
  cases b with
  | false => exact (d f hf false).comp (d g hg false)
  | true => exact (d g hg true).comp (d f hf true)

theorem pair_patches (T : Bits ≃ₜ Bits) (dp : DensePatches T) : Insert.Patches (pair T) := by
  intro b
  apply (dense_iff _ _).mp
  cases b with
  | false => exact dp
  | true => exact dp.inverse T.symm_apply_apply T.apply_symm_apply T.continuous

/-- A rational language description supplies the pointwise call condition. -/
theorem family_calls {F : Insert.Pair → Insert.Pair}
    (h : ∀ b, Transfer.Rational (view F b)) : Insert.Calls F := by
  intro b x
  by_cases hit : Transfer.Hit (view F b) x
  · obtain ⟨c, u, v, y, hc, rfl⟩ := hit
    refine Or.inr ⟨c, u, v, y, front_eq _ _, ?_⟩
    intro q z
    rw [← front_eq, ← front_eq]
    exact hc q z
  · exact Or.inl ⟨_, (h b).locality x hit⟩

/-- For either direction, one of the ordinary dyadic shift charts changes
the first bit of its input. -/
theorem shift_test (b : Bool) : ∃ x : Bits, x 0 ≠ Insert.binaryShift b x 0 := by
  cases b with
  | false => exact ⟨Insert.put [false, true] (fun _ => false), Bool.false_ne_true⟩
  | true => exact ⟨Insert.put [true, false] (fun _ => false), Ne.symm Bool.false_ne_true⟩

/-- If two streams first differ immediately after u, then every cylinder
containing both streams has prefix a prefix of u. -/
theorem patch_from_difference {T : Bits → Bits} {p u : Word} {x y z w : Bits}
    (hp : Patch T p) (hne : x 0 ≠ y 0)
    (hx : front u x = front p z) (hy : front u y = front p w) : Patch T u := by
  rcases comparable u p x z hx with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact Patch.extend T p d hp
  cases d with
  | nil => simpa using hp
  | cons b d =>
    rw [front_append] at hx hy
    have ex : x 0 = b := congrFun (front_inj u hx) 0
    have ey : y 0 = b := congrFun (front_inj u hy) 0
    exact (hne (ex.trans ey.symm)).elim

variable {F : Insert.Pair → Insert.Pair}

/-- The relative motion obtained by cancelling the blank template preserves
each request cylinder and is trivial away from those cylinders. -/
theorem request_at_motion (hf : Admissible F) (b : Bool) (q : Insert.Pair) (x : Bits)
    (hm : F Insert.blank (!b) (F q b x) ≠ x) :
    ∃ c p, p ∈ Transfer.calls (view F b) c ∧
      ∃ z w, x = front p z ∧ F Insert.blank (!b) (F q b x) = front p w := by
  have hb := hf.family.valid _ Insert.blank_valid
  have hit : Transfer.Hit (view F b) x := by
    by_contra hn
    have eq : F q b x = F Insert.blank b x := (hf.rational b).locality x hn q
    exact hm ((congrArg (F Insert.blank (!b)) eq).trans (hb.undo b x))
  obtain ⟨c, u, v, z, h, rfl⟩ := hit
  refine ⟨c, u, ⟨v, h⟩, z, q c z, rfl, ?_⟩
  have e : F q b (front u z) = F Insert.blank b (front u (q c z)) :=
    (h q z).trans (h Insert.blank (q c z)).symm
  rw [e]
  exact hb.undo b _

/-- It is enough to inspect the inverse requests. We test the inverse of
a forward call at a valid parameter that changes one prescribed bit. -/
theorem output_patch (hf : Admissible F) {T : Bits → Bits}
    (hs : ∀ c u, u ∈ Transfer.calls (view F true) c → Patch T u)
    {c : Bool} {u v : Word} (h : Transfer.Call (view F false) c u v) : Patch T v := by
  obtain ⟨x, hx⟩ := shift_test (!c)
  let y := Insert.binaryShift (!c) x
  have hy : Insert.binaryShift c y = x := by
    have e := Insert.binaryShift_valid.undo (!c) x
    rwa [Bool.not_not] at e
  have e : F Insert.binaryShift false (front u y) = front v x :=
    (h Insert.binaryShift y).trans (congrArg (front v) hy)
  have move : F Insert.blank false (F Insert.binaryShift true (front v x)) = front v y := by
    have inv : F Insert.binaryShift true (front v x) = front u y := by
      rw [← e]
      exact (hf.family.valid _ Insert.binaryShift_valid).undo false _
    rw [inv]
    exact h Insert.blank y
  have hn : F Insert.blank false (F Insert.binaryShift true (front v x)) ≠ front v x := by
    rw [move]
    exact fun he => hx (congrFun (front_inj v he.symm) 0)
  obtain ⟨d, p, hp, z, w, hz, hw⟩ := request_at_motion hf true _ _ hn
  exact patch_from_difference (hs d p hp) hx hz (move.symm.trans hw)

/-- On the forward side the input labels are unchanged. -/
theorem forward_rational {G : Transfer.Family} (hg : Transfer.Rational G)
    {T : Bits → Bits} (fs : FiniteState T)
    (hs : ∀ c u v, Transfer.Call G c u v → Patch T v) :
    Transfer.Rational (fun q x => T (G q x)) := by
  refine ⟨fs.comp hg.1, Transfer.calls G, hg.bounded.regular, ?_, ?_⟩
  · rintro c u ⟨v, hv⟩
    obtain ⟨w, hw⟩ := hs c u v hv
    refine ⟨w, ?_⟩
    intro q x
    exact (congrArg T (hv q x)).trans (hw (q c x))
  · intro x hx q
    apply congrArg T
    apply hg.locality x _ q
    rintro ⟨c, u, v, y, hv, he⟩
    exact hx ⟨c, u, y, ⟨v, hv⟩, he⟩

/-- On the inverse side the new input labels are the regular image under T.
No hypothesis on the inverse oracle is needed. -/
theorem backward_rational {G : Transfer.Family} (hg : Transfer.Rational G)
    (T : Bits ≃ₜ Bits) (fs : FiniteState T)
    (hs : ∀ c u, u ∈ Transfer.calls G c → Patch T u) :
    Transfer.Rational (fun q x => G q (T.symm x)) := by
  have fi : FiniteState T.symm :=
    fs.inverse T.symm_apply_apply T.apply_symm_apply T.symm.continuous
  refine ⟨hg.1.comp fi, fun c => outputs T (Transfer.calls G c),
    fun c => (hg.bounded.regular c).outputs T fs, ?_, ?_⟩
  · rintro c w ⟨u, ⟨v, hv⟩, hw⟩
    refine ⟨v, ?_⟩
    intro q x
    change G q (T.symm (front w x)) = _
    rw [← hw, T.symm_apply_apply, hv q x]
  · intro x hx q
    apply hg.locality (T.symm x) _ q
    rintro ⟨c, u, v, y, hv, he⟩
    obtain ⟨w, hw⟩ := hs c u ⟨v, hv⟩
    exact hx ⟨c, w, y, ⟨u, ⟨v, hv⟩, hw⟩, (T.symm_apply_eq.mp he).trans (hw y)⟩

/-- Template reattachment preserves admissibility of the actual paired
composite at every parameter, including parameters that are not valid pairs. -/
theorem admissible (hf : Admissible F) (T : Bits ≃ₜ Bits)
    (inc : ∀ x y, Insert.Earlier x y → Insert.Earlier (T x) (T y))
    (fs : FiniteState T) (dp : DensePatches T)
    (hs : ∀ c u, u ∈ Transfer.calls (view F true) c → Patch T u) :
    Admissible (fun q => Insert.compose (pair T) (F q)) := by
  have rat : ∀ b, Transfer.Rational (view (fun q => Insert.compose (pair T) (F q)) b) := by
    rintro (_ | _)
    · exact forward_rational (hf.rational false) fs (fun _ _ _ h => output_patch hf hs h)
    · exact backward_rational (hf.rational true) T fs hs
  exact ⟨⟨fun q hq => (pair_valid T inc).compose (hf.family.valid q hq),
    family_calls rat, compose_patches (pair_patches T dp) hf.family.patches⟩, rat⟩

#print axioms K2179.Postcompose.admissible

variable {α : Type*} {d : α → Word} {G : α → Insert.Pair → Insert.Pair}

/-- Every request of a stored family refines some storage cylinder. The
proof uses the two packing formulas and the template inverse at blank. -/
theorem store_request_patch (hd : Insert.Sep d) (hf : Admissible (Insert.store d G))
    {T : Bits → Bits} (hs : ∀ i, Patch T (d i)) {b c : Bool} {u v : Word}
    (h : Transfer.Call (view (Insert.store d G) b) c u v) : Patch T u := by
  obtain ⟨x, hx⟩ := shift_test c
  let y := Insert.binaryShift c x
  let A := Insert.store d G
  have eq : A Insert.binaryShift b (front u x) = A Insert.blank b (front u y) :=
    (h Insert.binaryShift x).trans (h Insert.blank y).symm
  have move : A Insert.blank (!b) (A Insert.binaryShift b (front u x)) = front u y := by
    rw [eq]
    exact (hf.family.valid _ Insert.blank_valid).undo b _
  have hit : Insert.Hit d (front u x) := by
    by_contra hn
    have out (q : Insert.Pair) (a : Bool) : A q a (front u x) = front u x :=
      Insert.pack_out hn (fun i => G i q) a
    rw [out, out] at move
    exact hx (congrFun (front_inj u move) 0)
  obtain ⟨i, z, hz⟩ := hit
  have inside (q : Insert.Pair) (a : Bool) (t : Bits) :
      A q a (Insert.put (d i) t) = Insert.put (d i) (G i q a t) :=
    Insert.pack_in hd (fun j => G j q) a i t
  rw [hz, inside, inside] at move
  exact patch_from_difference (hs i) hx (hz.trans (front_eq _ _).symm)
    (move.symm.trans (front_eq _ _).symm)

/-- This form applies directly to a normal form stored on the disjoint
charts d. Only prefix substitutions on the *outer* charts are required. -/
theorem admissible_store (hd : Insert.Sep d) (hf : Admissible (Insert.store d G))
    (T : Bits ≃ₜ Bits)
    (inc : ∀ x y, Insert.Earlier x y → Insert.Earlier (T x) (T y))
    (fs : FiniteState T) (dp : DensePatches T) (hs : ∀ i, Patch T (d i)) :
    Admissible (fun q => Insert.compose (pair T) (Insert.store d G q)) := by
  apply admissible hf T inc fs dp
  rintro c u ⟨v, hv⟩
  exact store_request_patch hd hf hs hv

#print axioms K2179.Postcompose.admissible_store

end K2179.Postcompose
