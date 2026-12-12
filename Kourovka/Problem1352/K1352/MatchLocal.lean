import K1352.MatchSwitch

namespace K1352.Forest
open Match

variable {I X : Type} {T : I → Theory}
variable (F : Forest T X) (β : X → X)

abbrev before (u : F.Unary) : Option I := F.root u.val
abbrev after (u : F.Unary) : Option I := F.root (β u.val)
abbrev Outgoing (i : I) := Out F.before (F.after β) i
abbrev Incoming (i : I) := Into F.before (F.after β) i

/-- In color i vary just the values at the alien letters β(q) of the exits.
    The incoming terms after substitution encode those values. The original
    expressions for the exits recover them using lower native heights. -/
theorem match_color (hβ : Endo F.m β) (hinj : Set.InjOn β {x | F.supported x {0}})
    (hkid : ∀ {x y s}, F.supported x s → y ∈ F.kids x → F.supported y s)
    (i : I) {B : Type} [Finite B] [Nontrivial B] (M : Model (T i) B) :
    ∃ m : F.Outgoing β i → F.Incoming β i, Function.Injective m ∧
      ∀ q, F.ht (m q).val.val < F.ht q.val.val ∧
        F.ht (β q.val.val) < F.ht (β (m q).val.val) := by
  classical
  have : Finite (Change F.before (F.after β)) := F.finite_changes β hβ hinj hkid
  have : Finite (F.Outgoing β i) := finite_out F.before (F.after β) i
  have : Finite (F.Incoming β i) := finite_into F.before (F.after β) i
  let Q := F.Outgoing β i
  let P := F.Incoming β i
  let v : Q → X := fun q => β q.val.val
  let b₀ := Classical.choice (inferInstance : Nonempty B)
  let write (a : Q → B) (x : X) : B := if hx : ∃ q, v q = x then a hx.choose else b₀
  have inj : Function.Injective v := by
    intro q q' e
    exact Subtype.ext (Subtype.ext (hinj q.val.property.1 q'.val.property.1 e))
  have written (a : Q → B) (q : Q) : write a (v q) = a q := by
    have hx : ∃ r, v r = v q := ⟨q,rfl⟩
    simp only [write,dite_eq_left hx,inj hx.choose_spec]
  let read (a : Q → B) := F.lift i M (write a)
  have read_at (a : Q → B) (q : Q) : read a (β q.val.val) = a q :=
    (F.lift_at i M (write a) q.property.2).trans (written a q)
  let g (a : Q → B) (p : P) := read a (β p.val.val)
  apply hall (fun q : Q => F.ht q.val.val) (fun q => F.ht (β q.val.val))
    (fun p : P => F.ht p.val.val) (fun p => F.ht (β p.val.val)) g
  · intro p a b agree
    apply F.det p.property.2 (F.lift_pres i M (write a)) (F.lift_pres i M (write b))
    intro x hx
    have ax := F.alien p.property.2 hx
    rw [F.lift_at _ _ _ ax, F.lift_at _ _ _ ax]
    unfold write
    split
    · rename_i ex
      apply agree
      change F.ht (v ex.choose) < _
      rw [ex.choose_spec]
      exact F.lower hx
    · rfl
  · intro q a b agree
    rw [← read_at a q, ← read_at b q]
    apply F.det q.property.1 ((F.lift_pres i M (write a)).comp (hβ i))
      ((F.lift_pres i M (write b)).comp (hβ i))
    intro x hx
    have sx := hkid q.val.property.1 hx
    have ax := F.alien q.property.1 hx
    simp only [Function.comp_apply]
    by_cases bx : F.root (β x) = some i
    · have nonground : ¬ F.ground x := by
        intro ground
        have e : β x = x := ground β id hβ (fun k => Pres.ident (F.m k)) (by simp)
        exact ax ((congrArg F.root e.symm).trans bx)
      let p : P := ⟨⟨x,sx,nonground⟩,ax,bx⟩
      exact agree p (F.lower hx)
    · have miss : ¬ ∃ q' : Q, v q' = β x := by
        rintro ⟨r,e⟩
        have eq := hinj r.val.property.1 sx e
        exact ax ((congrArg F.root eq.symm).trans r.property.1)
      rw [F.lift_at _ _ _ bx, F.lift_at _ _ _ bx]
      simp [write,miss]

end K1352.Forest
