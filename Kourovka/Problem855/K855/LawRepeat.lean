import K855.LawTrace

/-! A repeated letter can be separated by a top translation. -/
noncomputable section
namespace K855.Word
universe u
open FreeGroup
open scoped Classical

variable {T : Type u} [Group T]

private theorem same_indices (g : ℕ → T) (s : T) (a : ℕ) (b c : Bool)
    (m r : Letters)
    (hi : Set.InjOn (Prod.fst : ℕ × T → ℕ)
      ↑((tagged g s ((a,b)::(m ++ (a,c)::r))).map Prod.fst).toFinset) :
    cond b s (s * (g a)⁻¹) =
      cond c (s * cond b (g a) (g a)⁻¹ * lift g (mk m))
        (s * cond b (g a) (g a)⁻¹ * lift g (mk m) * (g a)⁻¹) := by
  let s' := s * cond b (g a) (g a)⁻¹
  let t := s' * lift g (mk m)
  let x := cond b s (s * (g a)⁻¹)
  let y := cond c t (t * (g a)⁻¹)
  have hy : (a,y) ∈ (tagged g s' (m ++ (a,c)::r)).map Prod.fst :=
    mem_tagged.mpr ⟨m, c, r, rfl, rfl⟩
  have he : (a,x) = (a,y) := hi
    (by simp [tagged, x])
    (by simp only [Finset.mem_coe, List.mem_toFinset, tagged, List.map_cons,
        List.mem_cons]; exact Or.inr hy) rfl
  exact congrArg Prod.snd he

private theorem unused (g : ℕ → T) (m : Letters)
    (h : ∀ z ∈ m.map Prod.fst, g z = 1) : lift g (mk m) = 1 := by
  induction m with
  | nil => simp [lift_mk]
  | cons a l ih =>
    rcases a with ⟨a,b⟩
    have ha : g a = 1 := h _ (by simp)
    have hl := ih (fun z hz => h z (by simp [hz]))
    cases b <;> simpa [lift_mk, ha] using hl

private theorem moved (s t : T) (ht : t ≠ 1) : s ≠ s * t := by
  intro h
  apply ht
  exact mul_left_cancel (h.symm.trans (mul_one s).symm)

theorem tagged_split {T : Type u} [Group T] [Nontrivial T] {l : Letters}
    (hr : IsReduced l) (hn : ¬ (l.map Prod.fst).Nodup) :
    ∃ g : ℕ → T, ∀ s, ¬ Set.InjOn (Prod.fst : ℕ × T → ℕ)
      ↑((tagged g s l).map Prod.fst).toFinset := by
  induction l with
  | nil => simp at hn
  | cons d l ih =>
    rcases d with ⟨a,b⟩
    by_cases h : (l.map Prod.fst).Nodup
    · have ha : a ∈ l.map Prod.fst := by
        by_contra hno
        exact hn (List.nodup_cons.mpr ⟨hno,h⟩)
      obtain ⟨⟨z,c⟩, hz, he⟩ := List.mem_map.mp ha
      change z = a at he
      subst z
      obtain ⟨m,r,rfl⟩ := List.append_of_mem hz
      obtain ⟨t, ht⟩ := exists_ne (1 : T)
      cases m with
      | nil =>
        have hbc : b = c := (isReduced_cons_cons.mp hr).1 rfl
        subst c
        refine ⟨fun _ => t, ?_⟩
        intro s hi
        have e := same_indices (fun _ => t) s a b b [] r hi
        cases b
        · apply moved (s * t⁻¹) t⁻¹ (inv_ne_one.mpr ht)
          simpa [lift_mk] using e
        · apply moved s t ht
          simpa [lift_mk] using e
      | cons p m =>
        rcases p with ⟨z,d⟩
        simp only [List.cons_append, List.map_cons, List.nodup_cons] at h
        have hz : z ∉ m.map Prod.fst := fun hz => h.1 (by simp [hz])
        have haz : a ≠ z := by
          rintro rfl
          exact h.1 (by simp)
        let g : ℕ → T := fun j => if j = z then t else 1
        have hga : g a = 1 := by simp [g, haz]
        have hgz : g z = t := by simp [g]
        have hm : lift g (mk m) = 1 := unused g m (by
          intro j hj
          have hjz : j ≠ z := by rintro rfl; exact hz hj
          simp [g, hjz])
        have hm' : lift g (mk ((z,d)::m)) ≠ 1 := by
          cases d <;> simp [lift_mk, hgz] at hm ⊢ <;> simp [hm,ht]
        refine ⟨g, ?_⟩
        intro s hi
        have e := same_indices g s a b c ((z,d)::m) r hi
        apply moved s _ hm'
        cases b <;> cases c <;> simpa [hga] using e
    · have hr' : IsReduced l := hr.infix ⟨[(a,b)], [], by simp⟩
      obtain ⟨g, hg⟩ := ih hr' h
      refine ⟨g, ?_⟩
      intro s hi
      apply hg (s * cond b (g a) (g a)⁻¹)
      apply hi.mono
      intro z hz
      simp only [Finset.mem_coe, List.mem_toFinset, tagged, List.map_cons,
        List.mem_cons] at hz ⊢
      exact Or.inr hz

end K855.Word
