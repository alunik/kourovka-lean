import K814.Realize
import K814.Move
import K814.Truncate
import K814.Lex

namespace K814
open scoped Classical

/-- Shear the first projection at the desired level, then refine its
kernel by the original first coordinate. -/
theorem central_of_extension {G : Type} [Group G] (h : LN G)
    (s : ISeries (R (G := G))) (ext : Extends G) : CentralAt G := by
  intro A hA t ht
  have tn : t ≠ 1 := by
    intro e
    subst t
    exact ht 1 ⟨s.refl 1,s.refl 1⟩
  obtain ⟨U,g,p,f,sp,k,cmp,cent⟩ := truncate s t tn
  let F : G × Multiplicative ℤ →* U := {
    toFun x := f x.1 * f t ^ x.2.toAdd
    map_one' := by simp
    map_mul' := by
      intro x y
      change f (x.1*y.1) * f t ^ (x.2.toAdd + y.2.toAdd) =
        (f x.1 * f t ^ x.2.toAdd) * (f y.1 * f t ^ y.2.toAdd)
      rw [map_mul,zpow_add,mul_assoc,← mul_assoc (f y.1),← ((cent y.1).zpow_left _).eq]
      simp only [mul_assoc] }
  let π := MonoidHom.fst G (Multiplicative ℤ)
  have inj : ∀ x, F x = 1 → π x = 1 → x = 1 := by
    rintro ⟨x,n⟩ hf hx
    change x = 1 at hx
    subst x
    change f 1 * f t ^ n.toAdd = 1 at hf
    rw [map_one, one_mul, ← map_zpow] at hf
    by_cases hn : n.toAdd = 0
    · have eq : n = 1 := congrArg Multiplicative.ofAdd hn
      rw [eq]; rfl
    exact ((k _).mp hf (same_zpow t _ hn).2).elim
  let r := lexRel p R F π
  have lift (x : G) : F (x,1) = f x := by simp [F]
  have hr : ∀ x y : G, r (x,1) (y,1) ↔ R x y := by
    intro x y
    change (if F (y,1) = 1 then F (x,1) = 1 ∧ R x y else p (F (x,1)) (F (y,1))) ↔ _
    split
    · rename_i hy
      rw [lift] at hy ⊢
      exact ⟨And.right,fun hxy => ⟨(k _).mpr (fun htx => (k _).mp hy (s.trans htx hxy)),hxy⟩⟩
    · rename_i hy
      rw [lift] at hy
      rw [lift,lift]
      exact cmp x y hy
  let B := A ⊔ Subgroup.closure ({t} : Set G)
  have tb : t ∈ B := (show Subgroup.closure ({t} : Set G) ≤ B from le_sup_right)
    (Subgroup.subset_closure (Set.mem_singleton t))
  have fg : B.FG := hA.sup ((Subgroup.fg_iff _).mpr ⟨{t},rfl,Set.finite_singleton t⟩)
  obtain ⟨c,hc,cr⟩ := realize_mark h ext r (lex_series sp s F π inj) hr B fg
  have nt : f t ≠ 1 := fun e => (k t).mp e (s.refl t)
  have fm : F (1, Multiplicative.ofAdd 1) = f t := by simp [F]
  have he := cr ⟨t,tb⟩
  change (R c t ↔ r (1, Multiplicative.ofAdd 1) (t,1)) ∧
    (R t c ↔ r (t,1) (1, Multiplicative.ofAdd 1)) at he
  have nt' : F (t,1) ≠ 1 := by rw [lift]; exact nt
  have nm : F (1, Multiplicative.ofAdd 1) ≠ 1 := by rw [fm]; exact nt
  unfold r lexRel at he
  rw [ite_eq_right nt', ite_eq_right nm, fm, lift, iff_true_intro (sp.refl (f t)), iff_true, iff_true] at he
  exact ⟨c,he,fun a => hc ⟨a,(show A ≤ B from le_sup_left) a.property⟩⟩

end K814
