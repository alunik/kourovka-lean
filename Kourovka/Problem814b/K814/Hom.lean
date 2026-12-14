import K814.Extension
import K814.Forth

/-!
# Homogeneity from extension over finitely generated subgroups

A partial embedding and its inverse both preserve the level comparison.
Performing one extension in each direction at every step makes the final
embedding surjective on elements.
-/

namespace K814

variable {G : Type} [Group G]

private def respects (p : Part G) : Prop :=
  ∀ x y : p.D, R (p.f x) (p.f y) ↔ R x.val y.val

private noncomputable def reversePart (p : Part G) : Part G where
  D := p.f.range
  fg := by
    let : Group.FG p.D := p.fg
    exact Group.fg_of_surjective p.f.rangeRestrict_surjective
  f := p.D.subtype.comp (MonoidHom.ofInjective p.inj).symm.toMonoidHom
  inj := p.D.subtype_injective.comp (MonoidHom.ofInjective p.inj).symm.injective

private theorem reversePair (p : Part G) (x : p.D) :
    ∃ y : (reversePart p).D, y.val = p.f x ∧ (reversePart p).f y = x.val := by
  let e := MonoidHom.ofInjective p.inj
  refine ⟨e x, rfl, ?_⟩
  exact congrArg p.D.subtype (e.symm_apply_apply x)

private theorem reverseRespects (p : Part G) (hp : respects p) :
    respects (reversePart p) := by
  let e := MonoidHom.ofInjective p.inj
  change ∀ x y : p.f.range, R (e.symm x).val (e.symm y).val ↔ R x.val y.val
  intro x y
  have eqn (u : p.f.range) : p.f (e.symm u) = u.val :=
    MonoidHom.apply_ofInjective_symm p.inj u
  rw [← hp, eqn, eqn]

private theorem homExtend (hn : LN G) (sr : ISeries (R (G := G))) (ext : Extends G)
    (p : Part G) (hp : respects p) (x : G) :
    ∃ q : Part G, respects q ∧ p.Sub q ∧ x ∈ q.D := by
  let B := p.D ⊔ Subgroup.closure ({x} : Set G)
  have hB : B.FG := p.fg.sup ((Subgroup.fg_iff _).mpr ⟨{x}, rfl, Set.finite_singleton x⟩)
  have inc : p.D ≤ B := le_sup_left
  obtain ⟨f, hf, fix, pres⟩ := ext hn R sr B hB p.D p.fg inc p.f p.inj hp
  refine ⟨⟨B, hB, f, hf⟩, pres, fun a => ⟨Subgroup.inclusion inc a, rfl, fix a⟩, ?_⟩
  exact Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton x))

private theorem homSubTrans {p q t : Part G} (h : p.Sub q) (k : q.Sub t) : p.Sub t := by
  intro a
  obtain ⟨b, hb, fb⟩ := h a
  obtain ⟨c, hc, fc⟩ := k b
  exact ⟨c, hc.trans hb, fc.trans fb⟩

private theorem homSubMem {p q : Part G} (h : p.Sub q) {x : G} (hx : x ∈ p.D) :
    x ∈ q.D := by
  obtain ⟨a, ha, _⟩ := h ⟨x, hx⟩
  exact (show a.val = x from ha) ▸ a.property

/-- Include x in the domain, then include x in the range by extending the inverse. -/
private theorem homStep (hn : LN G) (sr : ISeries (R (G := G))) (ext : Extends G)
    (p : Part G) (hp : respects p) (x : G) :
    ∃ q : Part G, respects q ∧ p.Sub q ∧ x ∈ q.D ∧ ∃ y : q.D, q.f y = x := by
  obtain ⟨c, hc, hpc, hx⟩ := homExtend hn sr ext p hp x
  obtain ⟨d, hd, hcd, hy⟩ :=
    homExtend hn sr ext (reversePart c) (reverseRespects c hc) x
  have hsub : c.Sub (reversePart d) := by
    intro a
    obtain ⟨b, hb, fb⟩ := reversePair c a
    obtain ⟨u, hu, fu⟩ := hcd b
    obtain ⟨v, hv, fv⟩ := reversePair d u
    exact ⟨v, hv.trans (fu.trans fb), fv.trans (hu.trans hb)⟩
  obtain ⟨y, _, fy⟩ := reversePair d ⟨x, hy⟩
  exact ⟨reversePart d, reverseRespects d hd, homSubTrans hpc hsub, homSubMem hsub hx, y, fy⟩

/-- Totality and surjectivity on the two projections of the union of the graphs
give a single automorphism agreeing with every partial embedding. -/
private theorem homUnion (q : ℕ → Part G)
    (chain : ∀ n m, n ≤ m → (q n).Sub (q m))
    (cover : ∀ x : G, ∃ n, x ∈ (q n).D ∧ ∃ y : (q n).D, (q n).f y = x) :
    ∃ e : G ≃* G, ∀ n (a : (q n).D), e a.val = (q n).f a := by
  classical
  choose stage dom hit using cover
  let F : G → G := fun x => (q (stage x)).f ⟨x, dom x⟩
  have agree (n : ℕ) (a : (q n).D) : F a.val = (q n).f a := by
    let m := stage a.val
    obtain ⟨b, hb, fb⟩ := chain n (max n m) (le_max_left _ _) a
    obtain ⟨c, hc, fc⟩ := chain m (max n m) (le_max_right _ _) ⟨a.val, dom a.val⟩
    have e : c = b := Subtype.ext ((show c.val = a.val from hc).trans hb.symm)
    exact fc.symm.trans ((congrArg (q (max n m)).f e).trans fb)
  have together (x y : G) :
      ∃ n, ∃ a b : (q n).D, a.val = x ∧ b.val = y := by
    let n := max (stage x) (stage y)
    have hx : x ∈ (q n).D := homSubMem (chain _ n (le_max_left _ _)) (dom x)
    have hy : y ∈ (q n).D := homSubMem (chain _ n (le_max_right _ _)) (dom y)
    exact ⟨n, ⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl⟩
  have hmul (x y : G) : F (x * y) = F x * F y := by
    obtain ⟨n, a, b, rfl, rfl⟩ := together x y
    rw [agree n a, agree n b, ← map_mul]
    exact agree n (a * b)
  have hbij : Function.Bijective F := by
    constructor
    · intro x y h
      obtain ⟨n, a, b, rfl, rfl⟩ := together x y
      rw [agree n a, agree n b] at h
      exact congrArg Subtype.val ((q n).inj h)
    · intro x
      obtain ⟨y, hy⟩ := hit x
      exact ⟨y.val, (agree (stage x) y).trans hy⟩
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' F hmul) hbij, agree⟩

/-- Any flag-preserving embedding of a finitely generated subgroup extends
to an automorphism of the countable ambient group. -/
theorem hom_of_extension [Countable G] (hn : LN G) (sr : ISeries (R (G := G)))
    (ext : Extends G) (p : Part G)
    (h : ∀ x y : p.D, R (p.f x) (p.f y) ↔ R x.val y.val) :
    ∃ e : G ≃* G, ∀ x : p.D, e x.val = p.f x := by
  classical
  let A := {q : Part G // respects q}
  obtain ⟨enum, he⟩ := exists_surjective_nat G
  have step (n : ℕ) (a : A) :
      ∃ b : A, a.val.Sub b.val ∧ enum n ∈ b.val.D ∧
        ∃ y : b.val.D, b.val.f y = enum n := by
    obtain ⟨b, hb, hsub, hdom, hhit⟩ := homStep hn sr ext a.val a.property (enum n)
    exact ⟨⟨b, hb⟩, hsub, hdom, hhit⟩
  choose next hsub hdom hhit using step
  let s : ℕ → A := Nat.rec (motive := fun _ => A) ⟨p, h⟩ fun n a => next n a
  let q : ℕ → Part G := fun n => (s n).val
  have chain (n m : ℕ) (hle : n ≤ m) : (q n).Sub (q m) := by
    induction hle with
    | refl => exact fun a => ⟨a, rfl, rfl⟩
    | step _ ih => exact homSubTrans ih (hsub _ (s _))
  have cover (x : G) : ∃ n, x ∈ (q n).D ∧ ∃ y : (q n).D, (q n).f y = x := by
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n + 1, hdom n (s n), hhit n (s n)⟩
  obtain ⟨e, agree⟩ := homUnion q chain cover
  exact ⟨e, agree 0⟩

end K814

