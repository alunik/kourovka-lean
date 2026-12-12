import K1352.Evaluate
import K1352.Sum
namespace K1352.Forest
noncomputable section
open Classical
variable {I X Y : Type} {T : I → Theory} {F : Forest T X} {j : I} [AddCommGroup X]
variable (m : F.Matching F.beta j)
variable (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y)
include hadd

/-- Force the values at all sums simultaneously, by the height in the
two-variable forest. For an exit we impose the rule on its matched entry. -/
theorem Matching.many (B : Model (T j) Y) (b : Y) (a : ℕ → Y) :
    ∃ f, Pres (F.m j) B f ∧ F.Fixed j b f ∧ (∀ n, f (F.v n) = a n) ∧
      ∀ A : Finset ℕ, A.Nonempty → m.Rules b f (F.sv A) := by
  obtain ⟨d,hd⟩ := m.defaults B b a
  let V := {A : Finset ℕ // 1 < A.card} × F.Unary
  let e := fun v : V => F.real v.2 (F.sv v.1.val)
  let r := fun v : V => F.ht (F.beta v.2.val)
  have ne (v : V) : v.1.val.Nonempty :=
    Finset.card_pos.mp (Nat.lt_trans Nat.zero_lt_one v.1.property)
  have inj : Function.Injective e := by
    intro v w eq
    obtain ⟨h,k⟩ := F.sum_unique hadd (ne v) (ne w) eq
    exact Prod.ext (Subtype.ext h) k
  have ns (v : V) (n : ℕ) : ¬ F.supported (e v) {n} := by
    intro h
    obtain ⟨k,hk,hn⟩ := Finset.exists_mem_ne v.1.property n
    exact F.sum_sv_dep hadd v.2 hk (F.sum_avoids_of_supported h hn)
  have hk (v : V) (_ : F.root (e v) = some j) (w : V) (h : e w ∈ F.kids (e v)) :
      r w < r v := by
    rcases F.sum_kid hadd v.1.property h with hc | ⟨n,_,hn⟩ | ⟨u,hu,hr⟩
    · exact (ns w 0 (F.sum_support_mono hc (Set.empty_subset _))).elim
    · exact (ns w n hn).elim
    · have eq : w = (v.1,u) := inj hu
      rw [eq]
      exact hr
  let q (v : V) (z : V → Y) := (F.root (F.beta v.2.val)).elim b fun i =>
    if F.root v.2.val = some i then b else z (v.1,m.partner i v.2)
  have hq (v : V) (h : F.root (e v) ≠ some j) (z z' : V → Y)
      (he : ∀ w, r w < r v → z w = z' w) : q v z = q v z' := by
    unfold e at h
    rw [F.sum_root hadd _ _ v.1.property] at h
    unfold q
    cases hr : F.root (F.beta v.2.val) with
    | none => rfl
    | some i =>
      have hij : i ≠ j := fun t => h (hr.trans (congrArg some t))
      by_cases hu : F.root v.2.val = some i
      · simp [hu]
      · simpa [hu] using he (v.1,m.partner i v.2) (m.backward i hij v.2 hu hr).2.2
  obtain ⟨f,hf,hdef,he⟩ := F.assign B d e inj r b q hq hk
  obtain ⟨h0,hv,h1⟩ := hd f hf (by
    rintro x hx ⟨n,hn⟩
    exact hdef x hx fun v eq => ns v n (eq.symm ▸ hn))
  refine ⟨f,hf,h0,hv,?_⟩
  intro A ha
  by_cases hA : 1 < A.card
  · have val (u : F.Unary) (i : I) (hi : i ≠ j) (hr : F.root (F.beta u.val) = some i) :
        f (F.real u (F.sv A)) =
          if F.root u.val = some i then b else f (F.real (m.partner i u) (F.sv A)) := by
      have hal : F.root (F.real u (F.sv A)) ≠ some j := by
        rw [F.sum_root hadd u A hA, hr]
        exact fun h => hi (Option.some.inj h)
      simpa [e,q,hr] using he (⟨A,hA⟩,u) hal
    intro i hi u hu
    constructor
    · intro hr
      exact (val u i hi hr).trans (ite_eq_left hu)
    · intro hr
      obtain ⟨hu',hr',_⟩ := m.forward i hi u hu hr
      simpa only [ite_eq_right hu',m.invol] using (val (m.partner i u) i hi hr').symm
  · obtain ⟨n,rfl⟩ := Finset.card_eq_one.mp
      (Nat.le_antisymm (Nat.le_of_not_lt hA) (Finset.card_pos.mpr ha))
    simpa [sv] using h1 n

end
end K1352.Forest
