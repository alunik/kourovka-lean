import K1828.Defs

set_option autoImplicit false
namespace K1828

/-- A quotient of W is in the formation if all elements in the common kernel
of its tests on W are killed in this quotient. Binary subdirect closure suffices. -/
theorem detected {C : Set FG} (hc : IsFormation C) (hne : C.Nonempty) {W X : FG}
    (p : W →* X) (hp : Function.Surjective p)
    (hk : ∀ w : W, (∀ Y : FG, Y ∈ C → ∀ q : W →* Y, Function.Surjective q → q w = 1) →
      p w = 1) : X ∈ C := by
  let S : Set (Set W) := {s | ∃ Y : FG, Y ∈ C ∧ ∃ q : W →* Y,
    Function.Surjective q ∧ (q.ker : Set W) = s}
  have hS : S.Nonempty := by
    obtain ⟨A, hA⟩ := hne
    let T : FG := FG.mk PUnit
    have surj (Z : FG) : Function.Surjective (1 : Z →* T) :=
      fun t => ⟨1, Subsingleton.elim _ _⟩
    have hT : T ∈ C := hc.quot hA 1 (surj A)
    exact ⟨_, T, hT, 1, surj W, rfl⟩
  obtain ⟨s, ⟨Y, hY, q, hq, rfl⟩, hmin⟩ := S.toFinite.exists_minimal hS
  have hker : q.ker ≤ p.ker := by
    intro w hw
    apply hk
    intro Z hZ r hr
    let f := q.prod r
    let R : FG := FG.mk f.range
    let u : R →* Y := (MonoidHom.fst Y Z).comp f.range.subtype
    let v : R →* Z := (MonoidHom.snd Y Z).comp f.range.subtype
    have hR : R ∈ C := by
      apply hc.subdirect hY hZ u v
      · intro y
        obtain ⟨a, ha⟩ := hq y
        exact ⟨f.rangeRestrict a, ha⟩
      · intro z
        obtain ⟨a, ha⟩ := hr z
        exact ⟨f.rangeRestrict a, ha⟩
      · intro a b hab
        exact Subtype.ext hab
    have ht : (f.rangeRestrict.ker : Set W) ∈ S :=
      ⟨R, hR, f.rangeRestrict, f.rangeRestrict_surjective, rfl⟩
    have hle : (f.rangeRestrict.ker : Set W) ⊆ (q.ker : Set W) :=
      fun _ ha => show q _ = 1 from (congrArg u (MonoidHom.mem_ker.mp ha)).trans (map_one u)
    have hfw : f.rangeRestrict w = 1 := hmin ht hle hw
    exact (congrArg v hfw).trans (map_one v)
  let d : Y →* X := q.liftOfSurjective hq ⟨p, hker⟩
  apply hc.quot hY d
  intro x
  obtain ⟨w, rfl⟩ := hp x
  exact ⟨q w, q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq) ⟨p, hker⟩ w⟩

end K1828
