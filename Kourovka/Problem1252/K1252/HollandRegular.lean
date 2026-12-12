import K1252.Holland
import K1252.HollandOrder
import K1252.Walk

/-!
A regular lift of an arbitrary pointed action. Pull the lexicographic order back to
the free group by w ↦ (p w, w), using a right order to break ties. The projection
to the original orbit is monotone and intertwines every lattice-group term.
-/

set_option autoImplicit false
noncomputable section
namespace K1252
namespace Holland

variable {ι D E : Type} [LinearOrder D] [LinearOrder E]

theorem refine_order (X : ι → Perm D) (p : D) :
    ∃ _ : LinearOrder (FreeGroup ι), MulRightMono (FreeGroup ι) ∧ Monotone (walk X p) := by
  obtain ⟨o, hr⟩ := free_right_order (FreeGroup ι)
  let f : FreeGroup ι → Lex (D × FreeGroup ι) := fun w => toLex (walk X p w, w)
  have hinj : Function.Injective f := by
    intro a b h
    exact congrArg (fun z : Lex (D × FreeGroup ι) => (ofLex z).2) h
  have hle (a b : FreeGroup ι) : f a ≤ f b ↔
      walk X p a ≤ walk X p b ∧ (walk X p a = walk X p b → a ≤ b) :=
    Prod.Lex.toLex_le_toLex'
  refine ⟨LinearOrder.lift' f hinj, ⟨?_⟩, ?_⟩
  · intro a b c h
    change f b ≤ f c at h
    change f (b * a) ≤ f (c * a)
    rw [hle] at h ⊢
    rw [walk_mul, walk_mul, walk_le]
    refine ⟨h.1, fun he => mul_le_mul_left (h.2 ?_) a⟩
    exact (FreeGroup.lift X a).unop.injective he
  · intro a b h
    exact ((hle a b).mp h).1

def rightAction (G : Type) [Group G] [LinearOrder G] [MulRightMono G] :
    G →* Perm G where
  toFun g := MulOpposite.op (OrderIso.mulRight g)
  map_one' := perm_ext (fun p => mul_one p)
  map_mul' g h := perm_ext fun p => (mul_assoc p g h).symm

def generators (ι : Type) [LinearOrder (FreeGroup ι)] [MulRightMono (FreeGroup ι)] :
    ι → Perm (FreeGroup ι) := fun i => rightAction (FreeGroup ι) (FreeGroup.of i)

theorem generators_regular (ι : Type) [LinearOrder (FreeGroup ι)] [MulRightMono (FreeGroup ι)] :
    Regular (generators ι) := by
  have he : FreeGroup.lift (generators ι) = rightAction (FreeGroup ι) := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of]
    rfl
  intro p
  unfold walk
  rw [he]
  exact (Equiv.mulLeft p).bijective

theorem project_term {X : ι → Perm D} {Y : ι → Perm E} {π : D → E} (hm : Monotone π)
    (he : ∀ p i, π (act p (X i)) = act (π p) (Y i))
    (t : Term ι) (p : D) : π (act p (t.eval X)) = act (π p) (t.eval Y) := by
  induction t generalizing p with
  | var i => exact he p i
  | one => rfl
  | mul a b ha hb => simp only [Term.eval, act_mul, hb, ha]
  | inv a ha =>
    have h := ha (act p (a.eval X)⁻¹)
    rw [act_cancel'] at h
    rw [Term.eval, Term.eval, h, act_cancel]
  | sup a b ha hb => simp only [Term.eval, act_sup, hm.map_sup, ha, hb]
  | inf a b ha hb => simp only [Term.eval, act_inf, hm.map_inf, ha, hb]

end Holland

/-- It suffices to check just the canonical actions for all right orders on the free group. -/
theorem split_of_right_orders {ι κ : Type} {T : κ → Term ι} {S : ι → Term κ}
    (h : ∀ [LinearOrder (FreeGroup ι)] [MulRightMono (FreeGroup ι)],
      run S (run T (Holland.generators ι)) = Holland.generators ι) : Split T S := by
  apply split_of_chains
  intro D _ X
  funext i
  apply perm_ext
  intro p
  obtain ⟨o, hr, hm⟩ := Holland.refine_order X p
  let Z := Holland.generators ι
  have hv : ∀ w j, walk X p (act w (Z j)) = act (walk X p w) (X j) := by
    intro w j
    change walk X p (w * FreeGroup.of j) = _
    rw [walk_mul, walk_of]
  have ht : ∀ w j, walk X p (act w (run T Z j)) = act (walk X p w) (run T X j) :=
    fun w j => Holland.project_term hm hv (T j) w
  have he : walk X p (act 1 (run S (run T Z) i)) =
      act (walk X p 1) (run S (run T X) i) := Holland.project_term hm ht (S i) 1
  have hz : run S (run T Z) = Z := h
  rw [hz, hv, walk_one] at he
  exact he.symm

/-- The regular-action test applies to every rank. -/
theorem split_of_regular {ι κ : Type} {T : κ → Term ι} {S : ι → Term κ}
    (h : ∀ (D : Type) [LinearOrder D] (x : ι → Perm D), Regular x → run S (run T x) = x) :
    Split T S := by
  apply split_of_right_orders
  intro o hr
  exact h _ _ (Holland.generators_regular ι)

end K1252

#print axioms K1252.split_of_regular
