import K957.Residual
import K957.Cover

namespace K957

variable {x y z d : Set FG} {G : FG}

theorem subset_gen (x : Set FG) : x ⊆ gen x :=
  fun _ h _ _ le => le h

theorem gen_le (hy : IsForm y) (h : x ⊆ y) : gen x ⊆ y :=
  fun _ hg => hg y hy h

theorem gen_isForm (s : Set FG) : IsForm (gen s) where
  image f hf hg x hx h := hx.image f hf (hg x hx h)
  subdirect := by
    intro G h x hx le
    apply hx.subdirect
    intro g ne
    obtain ⟨U, u, w⟩ := h g ne
    exact ⟨U, u x hx le, w⟩

theorem cover_eq_gen (s : Set FG) : cover s = gen s := by
  apply Set.Subset.antisymm
  · rintro G ⟨E, f, hf, h⟩ x hx le
    refine hx.image f hf (hx.subdirect ?_)
    intro e ne
    obtain ⟨U, u, w⟩ := h e ne
    exact ⟨U, le u, w⟩
  · apply gen_le (cover_isForm s)
    intro G hg
    exact ⟨G, MonoidHom.id G, Function.surjective_id,
      fun _ ne => ⟨G, hg, MonoidHom.id G, Function.surjective_id, ne⟩⟩

theorem form_join (x y : Set FG) : IsForm (join x y) := gen_isForm _

theorem jLeft (x y : Set FG) : x ⊆ join x y :=
  fun _ h => subset_gen _ (Or.inl h : _ ∈ x ∪ y)
theorem jRight (x y : Set FG) : y ⊆ join x y :=
  fun _ h => subset_gen _ (Or.inr h : _ ∈ x ∪ y)
theorem jLeast (hz : IsForm z) (h : x ⊆ z) (k : y ⊆ z) : join x y ⊆ z :=
  gen_le hz (Set.union_subset h k)
theorem jMono {t : Set FG} (h : x ⊆ z) (k : y ⊆ t) : join x y ⊆ join z t :=
  jLeast (form_join _ _) (h.trans (jLeft _ _)) (k.trans (jRight _ _))

theorem join_comm (x y : Set FG) : join x y = join y x := by
  unfold join
  rw [Set.union_comm]

theorem joined {L : FG} (h : L ∈ join x y) :
    ∃ G : FG, ∃ f : G →* L, Function.Surjective f ∧ res x G ⊓ res y G = ⊥ ∧ G ∈ join x y := by
  have eq : join x y = cover (x ∪ y) := (cover_eq_gen _).symm
  rw [eq] at h
  obtain ⟨G, f, hf, hG⟩ := h
  exact ⟨G, f, hf, separates_inter_bot hG, eq.symm ▸
    (show G ∈ cover (x ∪ y) from ⟨G, MonoidHom.id G, Function.surjective_id, hG⟩)⟩

private theorem ker_aux {A B C : Subgroup G} [C.Normal]
    (h : A ⊓ B = ⊥) (k : C ≤ A) : A ⊓ (B ⊔ C) ≤ C := by
  intro g hg
  obtain ⟨b, hb, c, hc, he⟩ := Subgroup.mem_sup_of_normal_right.mp hg.2
  have hba : b ∈ A := by
    have H := A.mul_mem hg.1 (A.inv_mem (k hc))
    rwa [← he, mul_inv_cancel_right] at H
  have hb1 : b ∈ A ⊓ B := ⟨hba, hb⟩
  rw [h, Subgroup.mem_bot] at hb1
  rwa [← he, hb1, one_mul]

theorem modular (_hx : IsForm x) (hy : IsForm y) (hz : IsForm z) (xz : x ⊆ z) :
    join x y ∩ z = join x (y ∩ z) := by
  apply Set.Subset.antisymm
  · rintro L ⟨hL, hl⟩
    obtain ⟨E, f, hf, h, _⟩ := joined hL
    apply (form_join _ _).of_ker (G := E) f hf
    have h₁ := res_anti (jLeft x (y ∩ z)) E
    have h₂ := res_anti (jRight x (y ∩ z)) E
    rw [res_inter hy hz] at h₂
    exact (le_inf h₁ h₂).trans ((ker_aux h (res_anti xz E)).trans (res_le_ker f hf hl))
  · exact Set.subset_inter (jMono (Set.Subset.refl _) Set.inter_subset_left)
      (jLeast hz xz Set.inter_subset_right)

/-- Joining a common base to two arms gives intersection exactly the base. -/
theorem normalize_pair (hx : IsForm x) (hy : IsForm y) (hd : IsForm d)
    (hxy : x ∩ y ⊆ d) (hdy : d ⊆ join y (x ∩ d)) :
    join d x ∩ join d y = d := by
  rw [modular hd hx (form_join _ _) (jLeft _ _)]
  refine Set.Subset.antisymm (jLeast hd (Set.Subset.refl _) ?_) (jLeft _ _)
  have r : join d y ⊆ join (x ∩ d) y := by
    rw [join_comm (x ∩ d) y]
    exact jLeast (form_join _ _) hdy (jLeft _ _)
  have s : join (x ∩ d) y ∩ x ⊆ d := by
    rw [modular (hx.inter hd) hy hx Set.inter_subset_left]
    exact jLeast hd Set.inter_subset_right (fun _ h => hxy ⟨h.2, h.1⟩)
  exact fun _ h => s ⟨r h.2, h.1⟩

end K957
