import K1828.Detect

set_option autoImplicit false

namespace K1828

/-- The range consists of the word functions on the generating group. -/
private def evalWords (G : FG) (n : ℕ) : FreeGroup (Fin n) →* ((Fin n → G) → G) where
  toFun w x := FreeGroup.lift x w
  map_one' := funext fun x => map_one (FreeGroup.lift x)
  map_mul' u v := funext fun x => map_mul (FreeGroup.lift x) u v

/-- Intersect the kernels of all epimorphisms to groups in C. -/
private def vanishing (W : Type) [Group W] (C : Set FG) : Subgroup W where
  carrier := {w | ∀ Y : FG, Y ∈ C → ∀ q : W →* Y, Function.Surjective q → q w = 1}
  one_mem' := fun _ _ q _ => map_one q
  mul_mem' := by
    intro u v hu hv Y hY q hq
    rw [map_mul, hu Y hY q hq, hv Y hY q hq, one_mul]
  inv_mem' := by
    intro w hw Y hY q hq
    rw [map_inv, hw Y hY q hq, inv_one]

/-- The kernel intersection, viewed in the full group of functions. -/
def K (G : FG) (C : Set FG) (n : ℕ) : Subgroup ((Fin n → G) → G) :=
  (vanishing (evalWords G n).range C).map (evalWords G n).range.subtype

theorem K_anti (G : FG) {C D : Set FG} (h : C ⊆ D) (n : ℕ) : K G D n ≤ K G C n := by
  unfold K
  apply Subgroup.map_mono
  intro w hw Y hY
  exact hw Y (h hY)

private theorem eval_map {G : FG} {m n : ℕ} (σ : Fin m → Fin n) (x : Fin n → G)
    (w : FreeGroup (Fin m)) :
    FreeGroup.lift x (FreeGroup.map σ w) = FreeGroup.lift (x ∘ σ) w :=
  FreeGroup.lift_unique (f := x ∘ σ) ((FreeGroup.lift x).comp (FreeGroup.map σ))
    (by intro i; simp) (x := w)

/-- Substitution acts on word functions by precomposition on tuples. -/
private def substitute (G : FG) {m n : ℕ} (σ : Fin m → Fin n) :
    (evalWords G m).range →* (evalWords G n).range where
  toFun f := ⟨fun x => f.val (x ∘ σ), by
    obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp f.property
    refine MonoidHom.mem_range.mpr ⟨FreeGroup.map σ w, ?_⟩
    funext x
    rw [← hw]
    exact eval_map σ x w⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' := by intro u v; apply Subtype.ext; rfl

private theorem substitute_surjective (G : FG) {m n : ℕ} (σ : Fin m → Fin n)
    (hs : Function.Surjective σ) : Function.Surjective (substitute G σ) := by
  intro f
  obtain ⟨u, rfl⟩ := (evalWords G n).rangeRestrict_surjective f
  obtain ⟨w, rfl⟩ := FreeGroup.map_surjective hs u
  refine ⟨(evalWords G m).rangeRestrict w, ?_⟩
  apply Subtype.ext
  funext x
  exact (eval_map σ x w).symm

theorem K_subst (G : FG) (C : Set FG) {m n : ℕ} (σ : Fin m → Fin n)
    (hs : Function.Surjective σ) {f : (Fin m → G) → G} (hf : f ∈ K G C m) :
    (fun x : Fin n → G => f (x ∘ σ)) ∈ K G C n := by
  unfold K at hf ⊢
  obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hf
  refine Subgroup.mem_map.mpr ⟨substitute G σ w, ?_, rfl⟩
  intro Y hY q hq
  exact hw Y hY (q.comp (substitute G σ)) (hq.comp (substitute_surjective G σ hs))

private def satisfies {n : ℕ} (w : FreeGroup (Fin n)) : Set FG :=
  {X | ∀ x : Fin n → X, FreeGroup.lift x w = 1}

private theorem eval_comp {X Y : FG} {n : ℕ} (p : X →* Y) (x : Fin n → X)
    (w : FreeGroup (Fin n)) :
    p (FreeGroup.lift x w) = FreeGroup.lift (p ∘ x) w :=
  FreeGroup.lift_unique (f := p ∘ x) (p.comp (FreeGroup.lift x))
    (by intro i; simp) (x := w)

/-- Each identity passes to quotients and subdirect products. -/
private theorem satisfies_formation {n : ℕ} (w : FreeGroup (Fin n)) :
    IsFormation (satisfies w) where
  quot := by
    intro X Y hX p hp y
    let x := Function.surjInv hp ∘ y
    have e : p ∘ x = y := funext fun i => Function.rightInverse_surjInv hp (y i)
    rw [← e, ← eval_comp, hX x, map_one]
  subdirect := by
    intro X Y Z hX hY p q _ _ h z
    apply h
    apply Prod.ext
    · exact (eval_comp p z w).trans ((hX _).trans (map_one p).symm)
    · exact (eval_comp q z w).trans ((hY _).trans (map_one q).symm)

/-- Finite groups satisfying every coefficient-free group identity of G. -/
def models (G : FG) : Set FG :=
  {X | ∀ (n : ℕ) (w : FreeGroup (Fin n)),
    (∀ y : Fin n → G, FreeGroup.lift y w = 1) → ∀ x : Fin n → X, FreeGroup.lift x w = 1}

theorem form_models (G : FG) : form G ⊆ models G := by
  intro X hX n w hw
  exact hX (satisfies w) (satisfies_formation w) hw

/-- An enumeration of X evaluates the word group onto X if X satisfies all identities of G. -/
private theorem word_epimorphism {G X : FG} (h : X ∈ models G) {n : ℕ}
    (x : Fin n → X) (hx : Function.Surjective x) :
    ∃ p : (evalWords G n).range →* X, Function.Surjective p := by
  let φ := (evalWords G n).rangeRestrict
  have hker : φ.ker ≤ (FreeGroup.lift x).ker := by
    change (evalWords G n).rangeRestrict.ker ≤ _
    rw [MonoidHom.ker_rangeRestrict]
    intro w hw
    have e : evalWords G n w = 1 := MonoidHom.mem_ker.mp hw
    have hG : G ∈ satisfies w := fun y => congrFun e y
    exact MonoidHom.mem_ker.mpr (h n w hG x)
  have hφ : Function.Surjective φ := (evalWords G n).rangeRestrict_surjective
  let p := φ.liftOfSurjective hφ ⟨FreeGroup.lift x, hker⟩
  have hcomp : p.comp φ = FreeGroup.lift x := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨p, fun a => ?_⟩
  obtain ⟨w, hw⟩ := FreeGroup.lift_surjective_of_surjective hx a
  exact ⟨φ w, (DFunLike.congr_fun hcomp w).trans hw⟩

theorem detect (G : FG) {C D : Set FG} (hC : IsFormation C) (hne : C.Nonempty)
    (hD : D ⊆ models G) (hk : ∀ n, K G C n ≤ K G D n) : D ⊆ C := by
  intro X hX
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  obtain ⟨p, hp⟩ := word_epimorphism (hD hX) e.symm e.symm.surjective
  let W : FG := FG.mk (evalWords G n).range
  refine detected (W := W) (X := X) hC hne p hp ?_
  change ∀ w : (evalWords G n).range, w ∈ vanishing (evalWords G n).range C → p w = 1
  intro w hw
  have hmem : (evalWords G n).range.subtype w ∈ K G C n := Subgroup.mem_map_of_mem _ hw
  have hw' : w ∈ vanishing (evalWords G n).range D :=
    (Subgroup.mem_map_iff_mem (evalWords G n).range.subtype_injective).mp (hk n hmem)
  exact hw' X hX p hp

end K1828
