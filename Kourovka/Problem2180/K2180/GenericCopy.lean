import K2180.GenericGrid

/-! Agreement of marked letters on the source neighborhoods, transported
by the signed change of coordinates. This is a local statement even in
the presence of infinitely many open occurrences. -/

noncomputable section
namespace K2180.Generic
open Set History Fibers Ports Local
open K2179.Localized (chart Site)
open K2179.Recurrence

variable {α κ : Type} {d : ℕ} {s : Tuple d} {a : Fin d} {C : κ → Chart}
  {p : Unit → Line} {T : Sites} {A E : Pattern α} {w : Word d} {H R : ℝ}
  {N : ℤ} {r₀ : ℕ} (P : Pair T N r₀)

theorem local_occurrence {M y : ℝ} (hM : M + 2 < 10 * P.k)
    (t : P.U.T) (hy : |y - center t| ≤ M) (A : Pattern α)
    (hit : Recursion.Hit (Pattern.boxes P.U A) y) :
    ∃ j z, chart t (A.c j z) = y := by
  obtain ⟨⟨u,j⟩,z,rfl⟩ := hit
  change |chart u (A.c j z) - center t| ≤ M at hy
  have h : t = u := by
    by_contra he
    obtain ⟨l,r⟩ := abs_le.mp hy
    obtain ⟨hl,hr⟩ := in_window u _ (A.inside j z)
    rcases centers_apart P t u he with hh|hh <;> linarith
  subst t
  exact ⟨j,z,rfl⟩

theorem matching_port {M y : ℝ} (hM : M + 2 < 10 * P.k)
    (t u : P.U.T) (hy : |y - center t| ≤ M) (b : Letter d)
    (hit : y ∈ portSet (common (Pattern.ports P.U A E)) a b) :
    grid t u y ∈ portSet (common (Pattern.ports P.U A E)) a b := by
  refine ⟨hit.1,?_⟩
  rcases b with ⟨b,_|_⟩
  · obtain ⟨j,z,rfl⟩ := local_occurrence P hM t hy E hit.2
    exact ⟨(u,j),z,(grid_chart t u _).symm⟩
  · obtain ⟨j,z,rfl⟩ := local_occurrence P hM t hy A hit.2
    exact ⟨(u,j),z,(grid_chart t u _).symm⟩

namespace Insertion
variable {P} (G : Insertion s a (common (Pattern.ports P.U A E)) C p)

lemma input_formula (j : P.U.T × α) (z : ℝ) :
    G.base a (chart j.1 (A.c j.2 z)) = chart j.1 (E.c j.2 (assigned G.f () z)) := by
  rw [base,marked,Function.update_self]
  exact G.carry.changed _ j z

lemma output_formula (j : P.U.T × α) (z : ℝ) :
    (G.base a)⁻¹ (chart j.1 (E.c j.2 z)) =
      chart j.1 (A.c j.2 ((assigned G.f ())⁻¹ z)) := by
  rw [base,marked,Function.update_self]
  exact (G.carry.changed _).inv j z

theorem local_rule {M y : ℝ} (hM : M + 2 < 10 * P.k)
    (t u : P.U.T) (hy : |y - center t| ≤ M) (b : Letter d)
    (rule : K2179.Baseline.RuleAt ternary (signed s b) M r₀) :
    grid t u (signed G.base b y) = signed G.base b (grid t u y) := by
  by_cases hit : y ∈ portSet (common (Pattern.ports P.U A E)) a b
  · rcases b with ⟨b,_|_⟩
    · have he : b = a := hit.1
      subst b
      obtain ⟨j,z,rfl⟩ := local_occurrence P hM t hy E hit.2
      change grid t u ((G.base a)⁻¹ _) = (G.base a)⁻¹ _
      rw [grid_chart t u (E.c j z),G.output_formula (t,j),G.output_formula (u,j)]
      exact grid_chart _ _ _
    · have he : b = a := hit.1
      subst b
      obtain ⟨j,z,rfl⟩ := local_occurrence P hM t hy A hit.2
      change grid t u (G.base a _) = G.base a _
      rw [grid_chart t u (A.c j z),G.input_formula (t,j),G.input_formula (u,j)]
      exact grid_chart _ _ _
  · have hn : grid t u y ∉ portSet (common (Pattern.ports P.U A E)) a b := by
      intro h
      have h' := matching_port P hM u t (by rwa [grid_dist]) b h
      rw [grid_cancel] at h'
      exact hit h'
    have ht : signed G.base b y = signed s b y := replace_fixed G.carry (assigned G.f) b y hit
    have hu : signed G.base b (grid t u y) = signed s b (grid t u y) :=
      replace_fixed G.carry (assigned G.f) b _ hn
    rw [ht,hu]
    exact grid_rule rule (P.matchU _ t.property _ u.property) hy

lemma grid_start (t u : P.U.T) (j : α) :
    G.fibers.Match (grid t u) (G.start (t,j)) (G.start (u,j)) := by
  have hi := G.cover.comp (grid_maps G.cover t u) (G.hi (t,j))
  have eq : ∀ z, grid t u (chart t (A.c j z)) = chart u (A.c j z) :=
    fun _ => grid_chart _ _ _
  intro z
  change grid t u (G.box (G.start (t,j)) z) = G.box (G.start (u,j)) z
  rw [G.box_start,G.box_start]
  exact Recursion.Enlargement.agree hi (G.hi (u,j)) eq _

lemma grid_inputs (t u : P.U.T) (i : G.I) (hi : i ∈ slice G.sites t) :
    ∃ j ∈ slice G.sites u, G.fibers.Match (grid t u) i j := by
  obtain ⟨hi,he⟩ := hi
  obtain ⟨⟨v,j⟩,rfl⟩ := hi
  have hv : v = t := (G.bySite_start Prod.fst (v,j) _).symm.trans he
  subst v
  have h : G.start (u,j) ∈ G.S := ⟨(u,j),rfl⟩
  exact ⟨G.start (u,j),⟨h,G.bySite_start Prod.fst (u,j) h⟩,G.grid_start t u j⟩

variable {G}
namespace Safe

theorem commutes (F : Safe P G w R H) (sep : H + 2*R + 4 + 2 < 10*P.k)
    (rule : ∀ b ∈ w, K2179.Baseline.RuleAt ternary (signed s b) (H + 2*R + 4) r₀)
    (t u : P.U.T) :
    G.fibers.Commutes G.lift w (G.fibers.district w a G.sites t) (grid t u) := by
  intro i hi b v r hw z
  let M := H + 2*R + 4
  have hb : b ∈ w := by rw [hw]; simp
  have h := G.cover.comp (grid_maps G.cover t u) (G.letters.signed_map b)
  have k := G.cover.comp (G.letters.signed_map b) (grid_maps G.cover t u)
  have e := G.cover.germ h k (Ioo (center t - M) (center t + M)) isOpen_Ioo
    (fun y hy => G.local_rule sep t u (abs_le.mpr
      ⟨by linarith [hy.1],by linarith [hy.2]⟩) b (rule b hb))
  apply e
  change G.cover.π (G.box (G.fibers.walk r i) z) ∈ Ioo (center t - M) (center t + M)
  rw [G.collapse]
  have hy := F.trace t hi b v r hw
  have h₀ := F.outer t
  unfold M
  exact ⟨by linarith [hy.1,h₀.1],by linarith [hy.2,h₀.2]⟩

end Safe
end Insertion
end K2180.Generic
