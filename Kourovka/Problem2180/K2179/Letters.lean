import K2179.NormalForm

/-! Move the fixed templates in an arbitrary word to its left. Represent
each signed occurrence by a freely chosen valid pair inserted into a common
cylinder, and pull each request back through the actual preceding letters. -/
namespace K2179.Letters
open K2179.Sep K2179.Layers K2179.Bridge K2179.NormalForm
open scoped Topology
noncomputable section

structure Letter where
  F : Insert.Pair → Insert.Pair
  ok : Admissible F

def Letter.inverse (L : Letter) : Letter :=
  ⟨fun q => Insert.flip true (L.F q),
    ⟨⟨fun q hq => (L.ok.family.valid q hq).flip true, fun _ => L.ok.family.calls _,
      fun _ => L.ok.family.patches _⟩, fun _ => L.ok.rational _⟩⟩

theorem continuous_valid {q : Insert.Pair} (h : Insert.Valid q) (b : Bool) :
    Continuous (q b) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_pi_nhds.mpr fun i => ?_
  obtain ⟨m, hm⟩ := h.cont b x (i+1)
  have H : ∀ᶠ y in 𝓝 x, ∀ j ∈ Set.Iio m, x j = y j := by
    refine (Filter.eventually_all_finite (Set.finite_Iio m)).mpr fun j _ => ?_
    exact ((isOpen_discrete ({x j} : Set Bool)).preimage (continuous_apply j)).eventually_mem
      (show x ∈ (fun y : Bits => y j) ⁻¹' {x j} from rfl) |>.mono fun y hy => Eq.symm hy
  exact tendsto_nhds_of_eventually_eq (H.mono fun y hy => (hm y hy i (by omega)).symm)

structure Template where
  T : Bits ≃ₜ Bits
  finite : FiniteState T
  dense : DensePatches T
  inc : ∀ x y, Insert.Earlier x y → Insert.Earlier (T x) (T y)

def Template.unit : Template :=
  ⟨Homeomorph.refl _, ⟨{id}, Set.finite_singleton _, fun p =>
    ⟨id, rfl, p, fun _ => rfl⟩⟩,
    fun p => ⟨[], p ++ [], fun _ => rfl⟩, fun _ _ h => h⟩

def Template.times (A B : Template) : Template :=
  ⟨B.T.trans A.T, A.finite.comp B.finite, A.dense.comp B.dense,
    fun x y h => A.inc _ _ (B.inc x y h)⟩

def Letter.atPair (L : Letter) {q : Insert.Pair} (h : Insert.Valid q) : Equiv.Perm Bits :=
  Insert.perm (L.ok.family.valid q h)

def Letter.base (L : Letter) : Template := by
  let h := L.ok.family.valid Insert.blank Insert.blank_valid
  refine ⟨⟨L.atPair Insert.blank_valid, continuous_valid h false, continuous_valid h true⟩,
    (L.ok.rational false).1, ?_, h.inc false⟩
  intro p
  obtain ⟨q,v,hv⟩ := L.ok.family.patches false p
  exact ⟨q, v, fun x => by rw [front_eq, front_eq]; exact hv x⟩

def one (p : Word) (_ : Unit) := p
theorem apart (p : Word) : Insert.Sep (one p) := fun _ _ _ _ _ => Subsingleton.elim ..

def into (p : Word) (q : Insert.Pair) := Insert.pack (one p) (fun _ => q)

theorem into_valid (p : Word) {q : Insert.Pair} (h : Insert.Valid q) :
    Insert.Valid (into p q) := Insert.pack_valid (apart p) (fun _ => h)

theorem into_in (p : Word) (q : Insert.Pair) (b : Bool) (x : Bits) :
    into p q b (front p x) = front p (q b x) := by
  rw [front_eq, front_eq]
  exact Insert.pack_in (apart p) (fun _ => q) b () x

theorem into_out (p : Word) {x : Bits} (hx : ¬ ∃ y, x = front p y)
    (q : Insert.Pair) (b : Bool) : into p q b x = x := by
  apply Insert.pack_out
  rintro ⟨_,y,e⟩
  exact hx ⟨y,e.trans (front_eq _ _).symm⟩

def sgn (b : Bool) : ℤ := if b then -1 else 1

theorem abs_sgn (b : Bool) : (sgn b).natAbs ≤ 1 := by cases b <;> decide

def layer {U : Code} (hu : Free U) (p : Word) (b : Bool)
    {q : Insert.Pair} (hq : Insert.Valid q) : Equiv.Perm Bits :=
  Insert.perm (Insert.pack_valid (disjoint (hu.suffix p)) (fun _ => hq.flip b))

theorem layer_acts {U : Code} (hu : Free U) (p : Word) (b : Bool)
    {q : Insert.Pair} (hq : Insert.Valid q) :
    Acts (suffixCode U p) (Insert.perm hq ^ sgn b) (layer hu p b hq) := by
  constructor
  · intro u h x
    rw [front_eq, front_eq]
    have e : (Insert.perm hq ^ sgn b) x = Insert.flip b q false x := by
      cases b <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte, zpow_one,
        zpow_neg_one] <;> rfl
    rw [e]
    exact Insert.pack_in (disjoint (hu.suffix p)) (fun _ => Insert.flip b q) false ⟨u,h⟩ x
  · intro x hx
    have h : ¬ Insert.Hit (subcharts (suffixCode U p)) x := by
      rintro ⟨i,y,e⟩
      exact hx ⟨i,i.property,y,e.trans (front_eq _ _).symm⟩
    exact Insert.pack_out h (fun _ => Insert.flip b q) false

def Letter.U (L : Letter) (b : Bool) := Transfer.calls (view L.F false) b

theorem Letter.free (L : Letter) (b : Bool) : Free (L.U b) :=
  fun _ hu _ hv => Transfer.free_calls _ _ (Set.mem_iUnion.mpr ⟨b,hu⟩)
    _ (Set.mem_iUnion.mpr ⟨b,hv⟩)

theorem Letter.reg (L : Letter) (b : Bool) : Reg (L.U b) :=
  (L.ok.rational false).bounded.regular b

theorem Letter.distinct (L : Letter) {u v : Word} {b c : Bool} (h : b ≠ c)
    (hu : u ∈ L.U b) (hv : v ∈ L.U c) (x y : Bits) : front u x ≠ front v y := by
  intro e
  have eq := Transfer.free_calls (view L.F false) _ (Set.mem_iUnion.mpr ⟨b,hu⟩)
    _ (Set.mem_iUnion.mpr ⟨c,hv⟩) x y e
  subst v
  obtain ⟨_,h1⟩ := hu
  obtain ⟨_,h2⟩ := hv
  exact h (h1.sign h2)

def Letter.part (L : Letter) (b : Bool) (p : Word)
    {q : Insert.Pair} (hq : Insert.Valid q) := layer (L.free b) p b hq

theorem Letter.do_part (L : Letter) (p : Word) (b : Bool) {q : Insert.Pair}
    (hq : Insert.Valid q) (u : Word) (hu : u ∈ L.U b) (x : Bits) :
    L.part b p hq (front u x) = front u (into p q b x) := by
  have act := layer_acts (L.free b) p b hq
  by_cases hit : ∃ z, x = front p z
  · obtain ⟨z,rfl⟩ := hit
    rw [into_in, ← front_append, ← front_append, part, act.1 _ ⟨u,hu,rfl⟩]
    cases b <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte, zpow_one, zpow_neg_one] <;> rfl
  · rw [into_out p hit, part, act.2]
    rintro ⟨_,⟨v,hv,rfl⟩,z,e⟩
    rw [front_append] at e
    have eq := L.free b u hu v hv _ _ e
    subst v
    exact hit ⟨z, front_inj u e⟩

theorem Letter.skip (L : Letter) (p : Word) {b c : Bool} (h : b ≠ c)
    {q : Insert.Pair} (hq : Insert.Valid q) (u : Word) (hu : u ∈ L.U b) (x : Bits) :
    L.part c p hq (front u x) = front u x := by
  apply (layer_acts (L.free c) p c hq).2
  rintro ⟨_,⟨v,hv,rfl⟩,z,e⟩
  rw [front_append] at e
  exact L.distinct h hu hv _ _ e

theorem Letter.split (L : Letter) (p : Word) {q : Insert.Pair} (hq : Insert.Valid q) :
    L.atPair (into_valid p hq) =
      L.base.T.toEquiv * (L.part false p hq * L.part true p hq) := by
  apply Equiv.ext
  intro x
  change L.F (into p q) false x =
    L.F Insert.blank false (L.part false p hq (L.part true p hq x))
  by_cases h : Transfer.Hit (view L.F false) x
  · obtain ⟨b,u,v,z,hc,rfl⟩ := h
    have hu : u ∈ L.U b := ⟨v,hc⟩
    change ∀ f y, L.F f false (front u y) = front v (f b y) at hc
    cases b
    · rw [L.skip p (by decide : false ≠ true) hq u hu, L.do_part p _ hq u hu, hc, hc]; rfl
    · rw [L.do_part p _ hq u hu, L.skip p (by decide : true ≠ false) hq u hu, hc, hc]; rfl
  · have off (b : Bool) : L.part b p hq x = x := by
      apply (layer_acts (L.free b) p b hq).2
      rintro ⟨_,⟨u,⟨v,hc⟩,rfl⟩,y,e⟩
      exact h ⟨b,u,v,_,hc,e.trans (front_append _ _ _)⟩
    rw [off, off]
    exact (L.ok.rational false).locality x h _

#print axioms Letter.split
end
end K2179.Letters
