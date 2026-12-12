import K55.Spanning

/-! Find one residue field retaining infinitely many of the translates. -/
set_option autoImplicit false
noncomputable section
namespace K55.OrbitImage
open Fiber

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {e : Γ →* RingAut R} (D : OrbitImage R M e)

def proj (p : Components R M) : A →+ V p := (project p).toAddMonoidHom.comp D.f

def allProj : A →+ ∀ p : Components R M, V p where
  toFun x p := D.proj p x
  map_zero' := funext fun p => map_zero (D.proj p)
  map_add' x y := funext fun p => map_add (D.proj p) x y

theorem component [IsNoetherianRing R] [Module.Finite R M] :
    ∃ p : Components R M, Set.Infinite {n : ℕ | D.proj p (v n) ≠ 0} := by
  have : Nontrivial M := by
    by_contra! h
    exact D.ne (AddMonoidHom.ext fun _ => Subsingleton.elim _ _)
  have : Finite (Components R M) := (components_finite R M).to_subtype
  have hn : D.allProj ≠ 0 := by
    obtain ⟨p⟩ := components_nonempty R M
    obtain ⟨a, ha⟩ := detects p D.f D.spans
    exact fun h => ha (congrFun (DFunLike.congr_fun h a) p)
  apply exists_component_v_ne_zero D.allProj hn
  intro g a ha
  funext p
  let q := pull (e g) (D.op g) (D.semi g) p
  change project p (D.f (act g a)) = 0
  rw [← D.equiv, ← lift_project (p := q) (e g) rfl _ (D.semi g)]
  have ht : project q (D.f a) = 0 := congrFun ha q
  rw [ht,map_zero]

def fixes (p : Components R M) (e : Γ →* RingAut R) : Subgroup Γ where
  carrier := {g | p.val = p.val.comap (e g)}
  one_mem' := by rw [Set.mem_ofPred_eq, map_one]; rfl
  mul_mem' := by
    intro x y hx hy
    change p.val = p.val.comap (e (x*y))
    rw [map_mul]
    exact Eq.trans hy (congrArg (Ideal.comap (e y)) hx)
  inv_mem' := by
    intro x hx
    change p.val = p.val.comap (e x⁻¹)
    rw [map_inv]
    have hh := congrArg (Ideal.comap (e x).symm) (show p.val = p.val.comap (e x) from hx)
    refine Eq.trans ?_ hh.symm
    ext r
    simp only [Ideal.mem_comap, RingEquiv.apply_symm_apply]

include D in
theorem period [IsNoetherianRing R] (p : Components R M) (g : Γ) :
    ∃ m : ℕ, 0 < m ∧ g ^ m ∈ fixes p e := by
  have : Finite (Components R M) := (components_finite R M).to_subtype
  let c : ℕ → Components R M := fun i => pull (e (g^i)) (D.op _) (D.semi _) p
  obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite c
  wlog lt : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.mp lt) hij.symm)
  refine ⟨j-i, by omega, ?_⟩
  have heq : p.val.comap (e (g^i)) = p.val.comap (e (g^j)) := congrArg Subtype.val h
  have heq' : g^j = g^(j-i) * g^i := by rw [← pow_add, Nat.sub_add_cancel lt.le]
  rw [heq',map_mul] at heq
  exact Ideal.comap_injective_of_surjective (f := (e (g^i) : R →+* R))
    (e (g^i)).surjective heq

end K55.OrbitImage



