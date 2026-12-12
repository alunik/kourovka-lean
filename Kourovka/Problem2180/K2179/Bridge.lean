import K2179.Insertion
import K2179.Transfer

/-! Combine the paired homeomorphism construction and the finite-state
argument. Both assertions hold for the same solution of the equations. -/
namespace K2179.Bridge

theorem front_eq (u : List Bool) (x : Insert.X) : Sep.front u x = Insert.put u x := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [Sep.front, Insert.put, ih]
    funext i
    cases i <;> rfl

def view (F : Insert.Pair → Insert.Pair) (b : Bool) : Transfer.Family := fun q => F q b

structure Admissible (F : Insert.Pair → Insert.Pair) : Prop where
  family : Insert.Family F
  rational : ∀ b, Transfer.Rational (view F b)

theorem Admissible.substitute {F G : Insert.Pair → Insert.Pair}
    (f : Admissible F) (g : Admissible G) : Admissible (fun q => F (G q)) :=
  ⟨f.family.substitute g.family, fun b => (f.rational b).substitute g.rational⟩

variable {ι : Type*} {d : Option ι → List Bool} {T : ι → Insert.Pair → Insert.Pair}

theorem slots (hd : Insert.Sep d) (hl : ∀ i, 0 < (d i).length)
    (hT : ∀ i, Insert.Family (T i)) :
    Transfer.Slots d (fun i => view (T i)) (view (Insert.solve d T)) := by
  have eq := Insert.solve_spec hd hl (fun i => (hT i).target)
  refine ⟨fun i => hl (some i), ?_, ?_, ?_⟩
  · intro b q x
    rw [front_eq, front_eq]
    exact (eq q).1 none b x
  · intro i b q x
    rw [front_eq, front_eq]
    exact (eq q).1 (some i) b x
  · intro b q x no
    apply (eq q).2 x _ b
    rintro ⟨i, y, he⟩
    exact no ⟨i, y, (he.trans (front_eq _ _).symm)⟩

theorem insert [Finite ι] (hd : Insert.Sep d) (hl : ∀ i, 0 < (d i).length)
    (hT : ∀ i, Admissible (T i)) : Admissible (Insert.solve d T) := by
  have hf := fun i => (hT i).family
  exact ⟨Insert.solve_family hd hl hf, (slots hd hl hf).rational (fun i => (hT i).rational)⟩

/-- Free values can still be placed in the distinguished cylinder after insertion,
and replacing the former parameter in every old letter preserves admissibility. -/
theorem persist [Finite ι] (hd : Insert.Sep d) (hl : ∀ i, 0 < (d i).length)
    (hT : ∀ i, Admissible (T i)) {F : Insert.Pair → Insert.Pair} (hf : Admissible F) :
    Admissible (fun q => F (Insert.solve d T q)) ∧
    ∀ q b x, Insert.solve d T q b (Insert.put (d none) x) = Insert.put (d none) (q b x) :=
  ⟨hf.substitute (insert hd hl hT), fun q b x =>
    (Insert.solve_spec hd hl (fun i => (hT i).family.target) q).1 none b x⟩


theorem addr_eq (n : ℕ) : Transfer.address n = Insert.addresses n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: Transfer.address n = true :: Insert.addresses n
    rw [ih]

theorem Admissible.stack {F : Insert.Pair → Insert.Pair} (hf : Admissible F) :
    Admissible (fun q => Insert.stack (F q)) := by
  refine ⟨Insert.stack_family hf.family, fun b => (hf.rational b).stack ?_ ?_⟩
  · intro n q x
    rw [addr_eq, front_eq, front_eq]
    exact Insert.pack_in Insert.addresses_sep (fun _ => F q) b n x
  · intro x no q
    have hn : ¬ Insert.Hit Insert.addresses x := by
      rintro ⟨n, y, he⟩
      exact no ⟨n, y, by rw [front_eq, addr_eq, he]⟩
    exact Insert.pack_out hn (fun _ => F q) b

/-- The recursive program that actually stores the requested stacks preserves
all three invariants, in both directions, and leaves an exact free slot. -/
theorem program [Finite ι] (hd : Insert.Sep d) (hl : ∀ i, 0 < (d i).length)
    (hT : ∀ i, Admissible (T i)) : Admissible (Insert.program d T) ∧
    (∀ q b x, Insert.program d T q b (Insert.put (d none) x) = Insert.put (d none) (q b x)) ∧
    (∀ b c, Sep.Reg (Transfer.calls (view (Insert.program d T) b) c)) := by
  have h : Admissible (Insert.program d T) :=
    insert (T := fun i f => Insert.stack (T i f)) hd hl (fun i => (hT i).stack)
  exact ⟨h, Insert.program_free hd hl (fun i => (hT i).family),
    fun b c => (h.rational b).bounded.regular c⟩

#print axioms persist
#print axioms program
end K2179.Bridge
