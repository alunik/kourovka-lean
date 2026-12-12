import K2179.Readout

/-! Interface between the spatial proof and the binary proof.

A block describes one refined tile type. Its geometry specifies how to
place an arbitrary letter with a surviving free occurrence into a new
stage, and what the corresponding power factors are on the output boxes.
The recursion, the word representing each factor, the word bound, and the
permanent identities are consequences, not fields of the interface. -/
namespace K2179.Readout
open K2179.Insert (X Pair Valid OnBox parallel S stack put perm)
open K2179.Letters (Letter Targets)
noncomputable section

variable {d : ℕ}

structure Block where
  τ : Type
  finite : Finite τ
  codes : Option τ → Sep.Word
  separated : Insert.Sep codes
  positive : ∀ t, 0 < (codes t).length
  C : Type
  targets : Targets τ C
  supply : Sep.Word → Sep.Word → C

/-- The free occurrence must be live even after implementing the requests. -/
structure Choice (B : Block) where
  Q : Letter
  i : Sep.Word
  j : Sep.Word
  free : ∀ q x, Q.F q false (Sep.front (i ++ B.codes none) x) =
    Sep.front (j ++ B.codes none) (q false x)

variable {B : Block}

def Choice.entry (c : Choice B) (k : B.τ) (q : Pair) : Pair :=
  B.targets.H k (B.supply c.i c.j) (c.Q.F q)

theorem Choice.valid (c : Choice B) (k : B.τ) {q : Pair} (hq : Valid q) :
    Valid (c.entry k q) :=
  B.targets.valid k _ _ (c.Q.ok.family.valid q hq)

def Written (c : Choice B) : Prop :=
  ∀ k q, Valid q → ∀ x, c.Q.F q false (Sep.front (c.i ++ B.codes (some k)) x) =
    Sep.front (c.j ++ B.codes (some k)) (stack (c.entry k q) false x)

theorem Block.write (B : Block) : ∃ c : Choice B, Written c := by
  let _ := B.finite
  obtain ⟨Q,i,j,hf,hw⟩ := B.targets.program B.separated B.positive B.supply
  exact ⟨⟨Q,i,j,hf⟩,hw⟩

def box {ι : Type} (w : Sep.Word) (a : ι × X → ℝ) : ι × X → ℝ :=
  fun p => a (p.1,Sep.front w p.2)

/-- What a single power factor looks like for a *general* choice of Q.
The actual q can vary independently between occurrences of the type.
The only requirement on A here is its old distinguished occurrence. -/
def Mounted (s : Fin d → Line) (a : Fin d) (p : Script d) (y : Line) (c : Choice B)
    (k : B.τ) : Prop :=
  ∃ (ι : Type) (q : ι → Pair) (hq : ∀ t, Valid (q t)) (u v : ι × X → ℝ) (m : Slot Line),
    (∀ t x, s a (u (t,x)) = v (t,c.Q.F (q t) false x)) ∧
    Access s a p m ∧
    OnBox m.inputShift.toEquiv (box (c.i ++ B.codes (some k)) u) (parallel (fun _ => S)) ∧
    OnBox m.outputShift.toEquiv (box (c.j ++ B.codes (some k)) v) (parallel (fun _ => S)) ∧
    OnBox y.toEquiv (fun x : ι × X => m.move (box (c.j ++ B.codes (some k)) v
      (x.1,put [true,false] x.2))) (parallel (fun t => perm (c.valid k (hq t))))

theorem Mounted.read {s : Fin d → Line} {a : Fin d} {p : Script d} {y : Line}
    {c : Choice B} {k : B.τ} (h : Mounted s a p y c k) (w : Written c) :
    eval s (doubleRead a p) = y := by
  obtain ⟨ι,q,hq,u,v,m,hu,access,hi,ho,hy⟩ := h
  rw [access.read]
  apply Operation.read (i := box (c.i ++ B.codes (some k)) u)
    (j := box (c.j ++ B.codes (some k)) v) (h := fun t => c.entry k (q t))
  refine ⟨fun t => c.valid k (hq t),hi,ho,hy,?_⟩
  intro t x
  simp only [box,hu,w k _ (hq t)]

/-- A power decomposed in the order of the cut factors followed by the
tile factors. A script is fixed before any positive exponent is specified.
The type descriptions, charts and local targets can all depend on N. -/
structure Layout (a : Fin d) (stages : Set (Set (Fin d → Line))) (U : Set (Fin d → Line))
    (g : Word d) (N : ℕ) (ps : List (Script d)) where
  β : Type
  blocks : β → Block
  σ : Type
  layers : List σ
  kind : σ → β
  slot : ∀ l, (blocks (kind l)).τ
  script : σ → Script d
  fixed : layers.map script = ps
  place : ∀ c : (b : β) → Choice (blocks b),
    ∃ V ∈ stages, V ⊆ U ∧ ∀ s ∈ V, ∃ y : σ → Line,
      eval s g ^ N = (layers.map y).prod ∧
      ∀ l, Mounted s a (script l) (y l) (c (kind l)) (slot l)

theorem Layout.impose {a : Fin d} {stages : Set (Set (Fin d → Line))}
    {U : Set (Fin d → Line)} {g : Word d} {N : ℕ} {ps : List (Script d)}
    (L : Layout a stages U g N ps) :
    ∃ V ∈ stages, V ⊆ U ∧ ∀ s ∈ V, eval s g ^ N = eval s (factorWord a ps) := by
  choose c hc using fun b => (L.blocks b).write
  obtain ⟨V,hV,sub,h⟩ := L.place c
  refine ⟨V,hV,sub,?_⟩
  intro s hs
  obtain ⟨y,he,hm⟩ := h s hs
  rw [he]
  refine Eq.trans ?_ (congrArg (fun p => eval s (factorWord a p)) L.fixed)
  generalize L.layers = l
  induction l with
  | nil => simp [factorWord,eval]
  | cons i l ih =>
    unfold factorWord at *
    rw [List.map_cons, List.prod_cons, List.map_cons, List.flatMap_cons, eval_append,
      (hm i).read (hc _), ih]

/-- The geometric data constructed in Stages and Shortening. -/
structure Geometry (d : ℕ) where
  a : Fin d
  stages : Set (Set (Fin d → Line))
  start : stages.Nonempty
  inhabited : ∀ U ∈ stages, U.Nonempty
  marked : ∃ i : Fin d, ∀ U ∈ stages, ∀ s ∈ U, s i ≠ 1
  spatial : ∀ U ∈ stages, ∀ g : Word d, ∃ ps : List (Script d), ∀ N : ℕ, 0 < N →
    Nonempty (Layout a stages U g N ps)

def Geometry.scheme (G : Geometry d) : Scheme Line d where
  stages := G.stages
  start := G.start
  inhabited := G.inhabited
  marked := G.marked
  refine := by
    intro U hU g
    obtain ⟨ps,h⟩ := G.spatial U hU g
    refine ⟨(factorWord G.a ps).length,fun N => ?_⟩
    cases N with
    | zero =>
      refine ⟨U,hU,Set.Subset.rfl,[],Nat.zero_le _,?_⟩
      intro s _
      simp [eval]
    | succ n =>
      obtain ⟨L⟩ := h _ (Nat.succ_pos n)
      obtain ⟨V,hV,sub,hw⟩ := L.impose
      exact ⟨V,hV,sub,_,le_rfl,hw⟩

theorem answer_of_geometry (G : Geometry d) : Question :=
  answer_of_line ⟨d,⟨G.scheme⟩⟩

#print axioms Block.write
#print axioms Layout.impose
#print axioms answer_of_geometry
end
end K2179.Readout
