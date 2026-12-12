import Roman.Basic

open scoped Pointwise
namespace Roman
variable {G H : Type*} [Group G] [Group H]

theorem RatSet.lift (f : G →* H) (hf : Function.Surjective f)
    {s : Set H} (h : RatSet s) : ∃ r : Set G, RatSet r ∧ f '' r = s := by
  induction h with
  | @finite s hs =>
    exact ⟨Function.surjInv hf '' s, .finite (hs.image _), by
      rw [Set.image_image]; simp [Function.surjInv_eq]⟩
  | union _ _ i j =>
    obtain ⟨x, hx, rfl⟩ := i
    obtain ⟨y, hy, rfl⟩ := j
    exact ⟨_, hx.union hy, Set.image_union _ _ _⟩
  | mul _ _ i j =>
    obtain ⟨x, hx, rfl⟩ := i
    obtain ⟨y, hy, rfl⟩ := j
    exact ⟨_, hx.mul hy, Set.image_mul f⟩
  | star _ i =>
    obtain ⟨x, hx, rfl⟩ := i
    exact ⟨_, hx.star, by rw [← Submonoid.coe_map, MonoidHom.map_mclosure]⟩

theorem IC.quot {N : Subgroup G} [N.Normal] (ic : IC G) (hN : N.FG) : IC (G ⧸ N) := by
  let q := QuotientGroup.mk' N
  have pre {s : Set (G ⧸ N)} (h : RatSet s) : RatSet (q ⁻¹' s) := by
    obtain ⟨r, hr, rfl⟩ := h.lift q (QuotientGroup.mk'_surjective N)
    have eq : q ⁻¹' (q '' r) = r * (N : Set G) := by
      ext x
      change (∃ y ∈ r, q y = q x) ↔ _
      rw [Set.mem_mul]
      constructor
      · rintro ⟨y,hy,e⟩
        exact ⟨y,hy,_,QuotientGroup.eq.mp e, mul_inv_cancel_left _ _⟩
      · rintro ⟨y,hy,z,hz,rfl⟩
        exact ⟨y,hy, QuotientGroup.eq.mpr (by simpa using hz)⟩
    rw [eq]
    exact hr.mul (.subgroup hN)
  intro s t hs ht
  have h := (ic (pre hs) (pre ht)).image q
  rwa [← Set.preimage_inter, Set.image_preimage_eq _ (QuotientGroup.mk'_surjective N)] at h

private def frame (a : G) (s : Set G) (b : G) := (fun x => a * x * b) '' s

private theorem frame_mem (a : G) {s : Set G} (b : G) {x : G} (hx : x ∈ s) :
    a * x * b ∈ Subgroup.closure (frame a s b) := Subgroup.subset_closure ⟨x,hx,rfl⟩

private theorem fg_frame {s : Set G} (hs : RatSet s) (a b : G) :
    (Subgroup.closure (frame a s b)).FG := by
  induction hs generalizing a b with
  | finite h => exact (Subgroup.fg_iff _).mpr ⟨_,rfl,h.image _⟩
  | union _ _ i j =>
    unfold frame at *
    rw [Set.image_union, Subgroup.closure_union]
    exact (i a b).sup (j a b)
  | @mul s t _ _ i j =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simpa [frame] using (Subgroup.FG.bot : (⊥ : Subgroup G).FG)
    rcases t.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
    · simpa [frame] using (Subgroup.FG.bot : (⊥ : Subgroup G).FG)
    let X := Subgroup.closure (frame a s (y*b))
    let Y := Subgroup.closure (frame (a*x) t b)
    suffices Subgroup.closure (frame a (s*t) b) = X ⊔ Y by
      rw [this]
      exact (i _ _).sup (j _ _)
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
      have l : X ≤ X ⊔ Y := le_sup_left
      have r : Y ≤ X ⊔ Y := le_sup_right
      have mem := (X ⊔ Y).mul_mem ((X ⊔ Y).mul_mem (l (frame_mem a (y*b) hu))
        ((X ⊔ Y).inv_mem (l (frame_mem a (y*b) hx)))) (r (frame_mem (a*x) b hv))
      change a * (u * v) * b ∈ X ⊔ Y
      convert mem using 1
      group
    · apply sup_le
      · apply (Subgroup.closure_le _).mpr
        rintro _ ⟨u,hu,rfl⟩
        change a * u * (y*b) ∈ Subgroup.closure (frame a (s*t) b)
        simpa only [mul_assoc] using frame_mem a b (Set.mul_mem_mul hu hy)
      · apply (Subgroup.closure_le _).mpr
        rintro _ ⟨v,hv,rfl⟩
        change a * x * v * b ∈ Subgroup.closure (frame a (s*t) b)
        simpa only [mul_assoc] using frame_mem a b (Set.mul_mem_mul hx hv)
  | @star s _ i =>
    let X := Subgroup.closure (frame a s b)
    let Y := Subgroup.closure ({a*b} : Set G)
    suffices Subgroup.closure (frame a (Submonoid.closure s) b) = X ⊔ Y by
      rw [this]
      exact (i _ _).sup ((Subgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_singleton _⟩)
    have hab : a*b ∈ X ⊔ Y :=
      (show Y ≤ X ⊔ Y from le_sup_right) (Subgroup.subset_closure (Set.mem_singleton _))
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x,hx,rfl⟩
      change a*x*b ∈ X ⊔ Y
      induction hx using Submonoid.closure_induction with
      | mem u hu => exact (show X ≤ X ⊔ Y from le_sup_left) (frame_mem a b hu)
      | one => simpa using hab
      | mul u v _ _ iu iv =>
        have e : a*(u*v)*b = a*u*b*(a*b)⁻¹*(a*v*b) := by group
        rw [e]
        exact (X ⊔ Y).mul_mem ((X ⊔ Y).mul_mem iu ((X ⊔ Y).inv_mem hab)) iv
    · apply sup_le
      · exact Subgroup.closure_mono (Set.image_mono Submonoid.subset_closure)
      · apply (Subgroup.closure_le _).mpr
        exact Set.singleton_subset_iff.mpr (by simpa using frame_mem a b ((Submonoid.closure s).one_mem))

theorem RatSet.fg {s : Set G} (h : RatSet s) : (Subgroup.closure s).FG := by
  simpa [frame] using fg_frame h 1 1

end Roman
