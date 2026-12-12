import K1252.FiberWalk
import K1252.FiberPerm
import K1252.FiberSplit

/-!
Regularity on a lexicographic lift is equivalent to regularity on the
basis of loops. These are the transfer statements for both inductions.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {D B : Type} [LinearOrder D] [LinearOrder B] {ι κ : Type}

theorem regular_from_base {X : ι → Perm D} {p : D} (h : Function.Bijective (walk X p)) :
    Regular X := by
  intro q
  obtain ⟨w,rfl⟩ := h.2 q
  have he : walk X (walk X p w) = walk X p ∘ Equiv.mulLeft w :=
    funext fun z => (walk_mul X p w z).symm
  rw [he]
  exact h.comp (Equiv.mulLeft w).bijective

theorem walk_block (X : ι → Perm D) (a : D × ι → Perm B) (v : D) (b : B) (w : FreeGroup ι) :
    walk (block X a) (toLex (v,b)) w = toLex (walk X v w, act b (along X a v w)) := by
  have h : FreeGroup.lift (block X a) = assembleHom.comp (FreeGroup.lift (lift X a)) := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    rfl
  rw [walk, h, MonoidHom.comp_apply]
  change act _ (assemble _) = _
  rw [act_assemble, base_word]
  rfl

namespace Tree
variable {X : ι → Perm D} {Y : κ → Perm D} {p : D} (R : Tree X p) (U : Tree Y p)

theorem walk_block_coords (a : D × ι → Perm B) (b : B) (v : D) (z : FreeGroup R.Basis) :
    walk (block X a) (toLex (p,b)) (R.expand z * R.rep v) =
      toLex (v, act (walk (R.hol a) b z) (R.transport a v)) := by
  rw [walk_block, walk_mul, along_mul, R.walk_expand, R.walk_rep, R.along_expand, act_mul]
  rfl

theorem regular_block_iff (a : D × ι → Perm B) :
    Regular (block X a) ↔ Regular (R.hol a) := by
  constructor
  · intro h b
    constructor
    · intro z w he
      have e : R.expand z * R.rep p = R.expand w * R.rep p := by
        apply (h (toLex (p,b))).1
        rw [R.walk_block_coords, R.walk_block_coords, he]
      exact R.read_expand_rep p z |>.symm.trans
        ((congrArg (R.read p) e).trans (R.read_expand_rep p w))
    · intro c
      obtain ⟨w, hw⟩ := (h (toLex (p,b))).2 (toLex (p,c))
      refine ⟨R.read p w, ?_⟩
      have e := R.walk_block_coords a b (walk X p w) (R.read p w)
      rw [R.expand_read_root, hw] at e
      have hev : p = walk X p w := congrArg (fun s => (ofLex s).1) e
      rw [← hev, R.transport_root, act_one] at e
      exact congrArg (fun s => (ofLex s).2) e.symm
  · intro h q
    let b := (ofLex q).2
    suffices Regular (block X a) from this q
    apply regular_from_base (p := toLex (p,b))
    constructor
    · intro w z he
      have hw := R.walk_block_coords a b (walk X p w) (R.read p w)
      have hz := R.walk_block_coords a b (walk X p z) (R.read p z)
      rw [R.expand_read_root] at hw hz
      rw [hw,hz] at he
      have hev : walk X p w = walk X p z := congrArg (fun s => (ofLex s).1) he
      rw [hev] at he
      have heb : act (walk (R.hol a) b (R.read p w)) (R.transport a (walk X p z)) =
          act (walk (R.hol a) b (R.read p z)) (R.transport a (walk X p z)) :=
        congrArg (fun s => (ofLex s).2) he
      have hread : R.read p w = R.read p z :=
        (h b).1 ((R.transport a (walk X p z)).unop.injective heb)
      exact R.coords.injective (Prod.ext hev hread)
    · intro y
      obtain ⟨⟨v,c⟩,rfl⟩ := toLex.surjective y
      obtain ⟨z,hz⟩ := (h b).2 (act c (R.transport a v)⁻¹)
      refine ⟨R.expand z * R.rep v, ?_⟩
      rw [R.walk_block_coords, hz, act_cancel']

theorem regular_extend_iff (A : R.Basis → Perm B) :
    Regular (block X (R.extend A)) ↔ Regular A := by
  rw [R.regular_block_iff, R.hol_extend]

theorem regular_induced_iff {T : κ → Term ι} (hY : run T X = Y) (A : R.Basis → Perm B) :
    Regular (run T (block X (R.extend A))) ↔ Regular (run (R.induced U T) A) := by
  rw [run_block, hY, U.regular_block_iff, R.run_induced]

theorem reverse_block_iff [Nonempty B] {T : κ → Term ι} {S : ι → Term κ}
    (h : Split T S) (hY : run T X = Y) (a : D × κ → Perm B) :
    run T (run S (block Y a)) = block Y a ↔
      run (R.induced U T) (run (U.induced R S) (U.hol a)) = U.hol a := by
  have hX : run S Y = X := by rw [← hY, h X]
  rw [run_block, hX, run_block, hY, R.reverse_iff U h hY, (block_injective Y).eq_iff]

theorem reverse_extend_iff [Nonempty B] {T : κ → Term ι} {S : ι → Term κ}
    (h : Split T S) (hY : run T X = Y) (A : U.Basis → Perm B) :
    run T (run S (block Y (U.extend A))) = block Y (U.extend A) ↔
      run (R.induced U T) (run (U.induced R S) A) = A := by
  rw [R.reverse_block_iff U h hY, U.hol_extend]

end Tree
end K1252.Fiber
