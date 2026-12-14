import K814.Merge
import K814.Isolate
import K814.Move

namespace K814
open scoped Classical

abbrev ZPair := Multiplicative ℤ × Multiplicative ℤ
variable {G : Type} [Group G]

def pairHom {x y : G} (c : Commute x y) : ZPair →* G where
  toFun t := x ^ t.1.toAdd * y ^ t.2.toAdd
  map_one' := by simp
  map_mul' a b := by
    change x ^ (a.1.toAdd + b.1.toAdd) * y ^ (a.2.toAdd + b.2.toAdd) = _
    rw [zpow_add,zpow_add,mul_assoc,← mul_assoc (x^b.1.toAdd),
        ((c.zpow_left _).zpow_right _).eq]
    simp only [mul_assoc]

def tier (t : ZPair) : ℕ := if t.1 = 1 then if t.2 = 1 then 0 else 1 else 2

theorem pairOrder {r : G → G → Prop} (s : ISeries r) {x y : G} (c : Commute x y)
    (h : ¬ r x y) (hy : y ≠ 1) :
    Function.Injective (pairHom c) ∧
    ∀ a b, r (pairHom c a) (pairHom c b) ↔ tier a ≤ tier b := by
  have hn : ¬ r y 1 := fun p => hy (s.sep _ p)
  have hn' : ¬ r x 1 := fun p => h (s.trans p (s.bot y))
  have hyx := (s.total y x).resolve_right h
  let top := fun t : ZPair => if t.1 = 1 then if t.2 = 1 then (1:G) else y else x
  have equiv (a : ZPair) : r (pairHom c a) (top a) ∧ r (top a) (pairHom c a) := by
    change r (x^a.1.toAdd * y^a.2.toAdd) _ ∧ r _ (x^a.1.toAdd * y^a.2.toAdd)
    by_cases h1 : a.1 = 1
    · simp only [top,h1,ite_true,show (1 : Multiplicative ℤ).toAdd = 0 from rfl,zpow_zero,one_mul]
      by_cases h2 : a.2 = 1
      · simp [h2,s.refl]
      · rw [ite_eq_right h2]
        have e := same_zpow y a.2.toAdd (show a.2.toAdd ≠ 0 from h2)
        exact ⟨s.of_R e.1,s.of_R e.2⟩
    · simp only [top,ite_eq_right h1]
      have e := same_zpow x a.1.toAdd (show a.1.toAdd ≠ 0 from h1)
      have ey : r (y^a.2.toAdd) y := s.of_R (show R (y^a.2.toAdd) y from
        ⟨1,by decide,by rw [pow_one]; exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton y)) _⟩)
      refine ⟨s.mul (s.of_R e.1) (s.trans ey hyx), ?_⟩
      rcases s.total (y^a.2.toAdd) (pairHom c a) with lo|lo
      · exact s.trans (s.of_R e.2) (by
          simpa [pairHom] using s.mul (s.refl (pairHom c a)) (s.trans (s.inv _) lo))
      · exact (h (s.trans (s.of_R e.2) (by
          simpa [pairHom] using s.mul (s.trans lo ey) (s.trans (s.inv _) ey)))).elim
  have ord (a b : ZPair) : r (pairHom c a) (pairHom c b) ↔ tier a ≤ tier b := by
    have hh : r (pairHom c a) (pairHom c b) ↔ r (top a) (top b) :=
      ⟨fun he => s.trans (equiv a).2 (s.trans he (equiv b).1),
       fun he => s.trans (equiv a).1 (s.trans he (equiv b).2)⟩
    rw [hh]
    unfold top tier
    split_ifs <;> simp [s.bot,s.refl,hn,hn',h,hyx]
  refine ⟨(injective_iff_map_eq_one _).2 ?_,ord⟩
  intro a ha
  have hv := (ord a 1).mp (by rw [ha,map_one]; exact s.refl _)
  by_cases h1 : a.1 = 1
  · by_cases h2 : a.2 = 1
    · exact Prod.ext h1 h2
    · simp [tier,h1,h2] at hv
  · simp [tier,h1] at hv

end K814
