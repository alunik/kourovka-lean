import K1252.FiberSpanning
import K1252.FiberRefine

/-!
Rebase a tree without changing its edges and compare bases of two trees.
Breadth-first construction at an arbitrary vertex selects a connecting edge
to each of its distinct neighbors, also after rebasing at the original root.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {D ι : Type} [LinearOrder D] {X : ι → Perm D} {p : D}

def Joins (X : ι → Perm D) (v u : D) (e : D × ι) :=
  (e.1 = v ∧ dst X e = u) ∨ (e.1 = u ∧ dst X e = v)

namespace Tree
variable (R : Tree X p)

include R in
theorem transitive (q : D) : Function.Surjective (walk X q) := by
  intro v
  refine ⟨(R.rep q)⁻¹ * R.rep v, ?_⟩
  rw [walk_mul, R.walk_rep_inv, R.walk_rep]

theorem propagate (P : D → Prop) (he : ∀ e, R.OnTree e → (P e.1 ↔ P (dst X e)))
    (u v : D) (hu : P u) : P v := by
  by_cases hp : P p
  · exact R.connected P hp he v
  · have hn : ¬ P u := R.connected (fun z => ¬P z) hp (fun e h => not_congr (he e h)) u
    exact (hn hu).elim

def rebase (q : D) : Tree X q where
  rep := fun v => (R.rep q)⁻¹ * R.rep v
  root := inv_mul_cancel _
  reaches := fun v => by
    change walk X q ((R.rep q)⁻¹ * R.rep v) = v
    rw [walk_mul, R.walk_rep_inv, R.walk_rep]
  connected := by
    intro P hp he v
    refine R.propagate P ?_ q v hp
    intro e h
    apply he e
    rw [mul_assoc, show R.rep e.1 * FreeGroup.of e.2 = R.rep (dst X e) from h]

@[simp] theorem rebase_onTree (q : D) (e : D × ι) :
    (R.rebase q).OnTree e ↔ R.OnTree e := by
  simp only [OnTree, rebase, mul_assoc, mul_right_inj]

variable (U : Tree X p)

def convert : FreeGroup R.Basis →* FreeGroup U.Basis where
  toFun z := U.read p (R.expand z)
  map_one' := by simp [read]
  map_mul' z w := by
    rw [map_mul, read, along_mul, R.walk_expand]
    rfl

theorem convert_expand (z : FreeGroup R.Basis) :
    U.expand (R.convert U z) = R.expand z := by
  change U.expand (U.read p (R.expand z)) = R.expand z
  simpa only [R.walk_expand, U.root, mul_one] using U.expand_read_root (R.expand z)

def basisIso : FreeGroup R.Basis ≃* FreeGroup U.Basis where
  toFun := R.convert U
  invFun := U.convert R
  left_inv z := R.expand_injective (by rw [U.convert_expand, R.convert_expand])
  right_inv z := U.expand_injective (by rw [R.convert_expand, U.convert_expand])
  map_mul' := map_mul (R.convert U)

theorem basisEquiv : Nonempty (R.Basis ≃ U.Basis) :=
  equal_rank (R.basisIso U)

end Tree

namespace Spanning
open Classical
variable (h : Function.Surjective (walk X p))

theorem depth_zero {v : D} (e : depth h v = 0) : v = p := by
  have hv : Reach X p v (depth h v) := Nat.find_spec (reach_of_transitive h v)
  rw [e] at hv
  cases hv
  rfl

theorem depth_neighbor {u : D} {e : D × ι} (he : Joins X p u e) : depth h u ≤ 1 := by
  apply Nat.find_min' (reach_of_transitive h u)
  rcases e with ⟨v,i⟩
  rcases he with ⟨a,b⟩ | ⟨a,b⟩
  · change v = p at a
    change act v (X i) = u at b
    subst v; subst u
    exact Reach.forward i .here
  · change v = u at a
    change act v (X i) = p at b
    subst v
    have e' : act p (X i)⁻¹ = u := by rw [← b, act_cancel]
    exact e' ▸ (Reach.backward i (Reach.here (X := X) (p := p)))

theorem choose_neighbor {u : D} {e : D × ι} (he : Joins X p u e) (hu : u ≠ p) :
    ∃ f, (Tree.of_transitive h).OnTree f ∧ Joins X p u f := by
  have hd := depth_neighbor h he
  have hl := prior_lt h u hu
  have hp : prior h u hu = p := depth_zero h (by omega)
  have hs := path_step h u hu
  unfold letter at hs
  split_ifs at hs with a
  · refine ⟨(prior h u hu, via h u hu), ?_, Or.inl ⟨hp,a⟩⟩
    change path h (prior h u hu) * FreeGroup.of (via h u hu) =
      path h (act (prior h u hu) (X (via h u hu)))
    rw [a, ← hs]
  · have a' := (prior_edge h u hu).resolve_left a
    refine ⟨(u,via h u hu), ?_, Or.inr ⟨rfl, a'.trans hp⟩⟩
    change path h u * FreeGroup.of (via h u hu) = path h (act u (X (via h u hu)))
    rw [a', hs, inv_mul_cancel_right]

end Spanning

namespace Tree
variable (R : Tree X p)

def centered (q : D) : Tree X p := (Tree.of_transitive (R.transitive q)).rebase p

theorem centered_neighbor (q : D) {u : D} {e : D × ι} (he : Joins X q u e) (hu : u ≠ q) :
    ∃ f, (R.centered q).OnTree f ∧ Joins X q u f := by
  obtain ⟨f,hf,hj⟩ := Spanning.choose_neighbor (R.transitive q) he hu
  exact ⟨f, (rebase_onTree _ _ _).mpr hf, hj⟩

end Tree
end K1252.Fiber
