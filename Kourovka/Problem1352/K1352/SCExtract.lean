import K1352.SCUniversal

namespace K1352

theorem sc_hom_eval {I X Y Z : Type} {T : I → Theory}
    (M : Models T X) (N : Models T Y) (f : X → Y)
    (hf : ∀ i, Pres (M i) (N i) f) (t : Tm (SumSig T) Z) (v : Z → X) :
    f (t.eval (sumOps M) v) = t.eval (sumOps N) (fun k => f (v k)) := by
  induction t with
  | var => rfl
  | app i ts ih =>
    simp only [Tm.eval]
    exact (hf i.1 i.2 _).trans (congrArg ((N i.1).op i.2) (funext ih))

theorem sc_hom_bin {I X Y : Type} {T : I → Theory}
    (M : Models T X) (N : Models T Y) (f : X → Y)
    (hf : ∀ i, Pres (M i) (N i) f) (t : Tm (SumSig T) Bool) (x y : X) :
    f (bin t (sumOps M) x y) = bin t (sumOps N) (f x) (f y) := by
  unfold bin
  rw [sc_hom_eval M N f hf]
  apply congrArg (fun v => t.eval (sumOps N) v)
  funext b
  cases b <;> rfl

/-- Naturality supplies a single syntactic witness on all carriers. -/
theorem natural_joint {I : Type} (T : I → Theory) (d : ℕ)
    (op : ∀ {X : Type}, Models T X → X → X → X)
    (hop : ∀ {X : Type} (M : Models T X), Law (op M) d)
    (nat : ∀ {X Y : Type} (M : Models T X) (N : Models T Y) (f : X → Y),
      (∀ i, Pres (M i) (N i) f) → ∀ x y, f (op M x y) = op N (f x) (f y)) :
    JointLaw T d := by
  obtain ⟨X,M,x,y,hgen,hfree⟩ := universal T
  obtain ⟨t,ht⟩ := hgen (op M x y)
  refine ⟨t, ?_⟩
  intro Y N
  have he : bin t (sumOps N) = op N := by
    funext a b
    obtain ⟨f,hf,hx,hy⟩ := hfree Y N a b
    calc
      bin t (sumOps N) a b = bin t (sumOps N) (f x) (f y) := by rw [hx, hy]
      _ = f (bin t (sumOps M) x y) := (sc_hom_bin M N f hf t x y).symm
      _ = f (op M x y) := congrArg f ht.symm
      _ = op N (f x) (f y) := nat M N f hf x y
      _ = op N a b := by rw [hx, hy]
  rw [he]
  exact hop N

/-- Use the equational constant of one summand as the point needed by
the other. They may be the same summand. -/
theorem joint_of_point {I : Type} (T : I → Theory) (d : ℕ) (i j : I)
    (p : ∀ {Y : Type}, Model (T i) Y → Y → Y)
    (hp : ∀ {Y Z : Type} (B : Model (T i) Y) (C : Model (T i) Z) (f : Y → Z),
      Pres B C f → ∀ y z, f (p B y) = p C z)
    (op : ∀ {Y : Type}, Model (T j) Y → Y → Y → Y → Y)
    (hop : ∀ {Y : Type} (B : Model (T j) Y) (b : Y), Law (op B b) d)
    (hn : ∀ {Y Z : Type} (B : Model (T j) Y) (C : Model (T j) Z) (f : Y → Z),
      Pres B C f → ∀ b x y, f (op B b x y) = op C (f b) (f x) (f y)) :
    JointLaw (fun k : {k // k = i ∨ k = j} => T k.val) d := by
  let U := {k // k = i ∨ k = j}
  let L : U → Theory := fun k => T k.val
  let a : U := ⟨i, Or.inl rfl⟩
  let b : U := ⟨j, Or.inr rfl⟩
  let g : ∀ {Y : Type}, Models L Y → Y → Y → Y :=
    fun M x y => op (M b) (p (M a) x) x y
  refine natural_joint L d @g ?_ ?_
  · intro Y M
    have localLaw (z : Y) : Law (g M) d := by
      have eq : g M = op (M b) (p (M a) z) := by
        funext x y
        exact congrArg (fun c => op (M b) c x y)
          (hp (M a) (M a) id (fun _ _ => rfl) x z)
      rw [eq]
      exact hop (M b) _
    exact ⟨fun x => (localLaw x).comm x, fun x => (localLaw x).assoc x,
      fun x => (localLaw x).kill x⟩
  · intro X Y M N f hf x y
    exact (hn (M b) (N b) f (hf b) (p (M a) x) x y).trans
      (congrArg (fun c => op (N b) c (f x) (f y)) (hp (M a) (N a) f (hf a) x (f x)))

end K1352
