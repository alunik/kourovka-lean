import K855.LawTrace

/-! Distinct occurrences in a shortest law never use the same
generator at the same positive starting point of the path. -/
noncomputable section
namespace K855.Word
universe u
open FreeGroup

variable {A : Cls.{u}} {P : Type u} [Group P] {g : ℕ → P} {w : FreeGroup ℕ}

private theorem no_collision (hg : Exact A g) (he : weight w = grade A)
    (s : P) (a : ℕ) (b d : Bool) (m r : Letters)
    (hr : IsReduced ((a,b) :: (m ++ (a,d) :: r)))
    (hlen : ((a,b) :: (m ++ (a,d) :: r)).length ≤ w.toWord.length)
    (h : cond d (s * cond b (g a) (g a)⁻¹ * lift g (mk m))
      (s * cond b (g a) (g a)⁻¹ * lift g (mk m) * (g a)⁻¹) =
      cond b s (s * (g a)⁻¹)) : False := by
  have hm : IsReduced m := hr.infix ⟨[(a,b)], (a,d)::r, by simp⟩
  simp only [List.length_cons, List.length_append] at hlen
  cases b <;> cases d
  · change s * (g a)⁻¹ * lift g (mk m) * (g a)⁻¹ = s * (g a)⁻¹ at h
    have hred : IsReduced (m ++ [(a,false)]) := hr.infix ⟨[(a,false)],r,by simp⟩
    apply short he hred (by simp) (by simp; omega)
    apply (hg _).mp
    change lift g (mk m * mk [(a,false)]) = 1
    rw [_root_.map_mul]
    apply mul_left_cancel (a := s * (g a)⁻¹)
    simpa [lift_mk, mul_assoc] using h
  · change s * (g a)⁻¹ * lift g (mk m) = s * (g a)⁻¹ at h
    have hn : m ≠ [] := by
      rintro rfl
      simp [isReduced_cons_cons] at hr
    apply short he hm hn (by omega)
    apply (hg _).mp
    exact mul_left_cancel (a := s * (g a)⁻¹) (by simpa only [mul_one] using h)
  · change s * g a * lift g (mk m) * (g a)⁻¹ = s at h
    have hn : m ≠ [] := by
      rintro rfl
      simp [isReduced_cons_cons] at hr
    apply short he hm hn (by omega)
    apply (hg _).mp
    apply mul_left_cancel (a := s * g a)
    simpa using congrArg (· * g a) h
  · change s * g a * lift g (mk m) = s at h
    have hred : IsReduced ((a,true) :: m) := hr.infix ⟨[], (a,true)::r, by simp⟩
    apply short he hred (by simp) (by simp; omega)
    apply (hg _).mp
    apply mul_left_cancel (a := s)
    simpa [lift_mk, mul_assoc] using h

private theorem nodup_aux (hg : Exact A g) (he : weight w = grade A)
    (l : Letters) (hr : IsReduced l) (hlen : l.length ≤ w.toWord.length) (s : P) :
    ((tagged g s l).map Prod.fst).Nodup := by
  induction l generalizing s with
  | nil => simp [tagged]
  | cons c l ih =>
    rcases c with ⟨a,b⟩
    simp only [tagged, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (hr.infix ⟨[(a,b)], [], by simp⟩) (by simp at hlen; omega) _⟩
    intro h
    obtain ⟨m,d,r,rfl,eq⟩ := mem_tagged.mp h
    exact no_collision hg he s a b d m r hr hlen eq

theorem tagged_nodup (hg : Exact A g) (he : weight w = grade A) (s : P) :
    ((tagged g s w.toWord).map Prod.fst).Nodup :=
  nodup_aux hg he _ isReduced_toWord le_rfl s

end K855.Word
