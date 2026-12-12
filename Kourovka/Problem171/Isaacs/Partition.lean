import Isaacs.Blocks

/-! Covering and uniqueness, including the boundaries between the three families. -/
noncomputable section
set_option autoImplicit false
namespace Isaacs

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable (L : K →ₗ[F] F)

/-- All rational columns including the identity. -/
def Inside (F : Type) [Field F] [Algebra F K] (g : V K) : Prop :=
  ∃ (h : D F) (t : E K), tensor h t = g

def parts : Set (Subgroup (V K)) :=
  {H | (∃ g : V K, ¬Inside F g ∧ line g = H) ∨
       (∃ (h : D F) (c : K), h ≠ 0 ∧ blade L h c = H) ∨
       (∃ s : K, s ≠ 0 ∧ row L s = H)}

theorem covering (x : V K) (hx : x ≠ 1) : ∃ H ∈ parts L, x ∈ H := by
  by_cases hi : Inside F x
  · obtain ⟨h,t,rfl⟩ := hi
    have hh : h ≠ 0 := by intro e; apply hx; rw [e,zero_tensor]
    by_cases hd : defect L t = 0
    · have e : vertical L t.2 = t := Prod.ext (sub_eq_zero.mp hd).symm rfl
      have hn : t.2 ≠ 0 := by
        intro he
        apply hx
        have hz : t = 0 := by
          calc
            t = vertical L t.2 := e.symm
            _ = 0 := by rw [he]; ext <;> simp [vertical,liftF]
        rw [hz,tensor_zero]
      exact ⟨row L t.2,Or.inr (Or.inr ⟨t.2,hn,rfl⟩),mem_row L |>.mpr ⟨h,by rw [e]⟩⟩
    · let c := t.2 / defect L t
      have e : track L c (defect L t) = t := by
        unfold track c
        rw [div_mul_cancel₀ _ hd]
        exact Prod.ext (sub_add_cancel _ _) rfl
      exact ⟨blade L h c,Or.inr (Or.inl ⟨h,c,hh,rfl⟩),(mem_blade L).mpr ⟨_,by rw [e]⟩⟩
  · exact ⟨line x,Or.inl ⟨x,hi,rfl⟩,mem_line.mpr ⟨1,scale_one x⟩⟩

lemma outside_only {g x : V K} (hout : ¬Inside F g) (hx : x ≠ 1)
    (hm : x ∈ line g) : ¬Inside F x := by
  obtain ⟨a,rfl⟩ := mem_line.mp hm
  have ha : a ≠ 0 := by rintro rfl; exact hx (scale_zero g)
  rintro ⟨h,t,e⟩
  apply hout
  refine ⟨h,a⁻¹ • t,?_⟩
  rw [← scale_tensor,e,scale_comp,inv_mul_cancel₀ ha,scale_one]

lemma blade_unique {x : V K} (hx : x ≠ 1) {h k : D F} {c d : K}
    (hm : x ∈ blade L h c) (hn : x ∈ blade L k d) :
    blade L h c = blade L k d := by
  obtain ⟨b,rfl⟩ := (mem_blade L).mp hm
  obtain ⟨e,he⟩ := (mem_blade L).mp hn
  obtain ⟨a,ha,ht,hk⟩ := factor hx he.symm
  rw [track_smul] at ht
  have hb : b ≠ 0 := by rintro rfl; simp at hx
  have hb' : b = a • e := by simpa using congrArg (defect L) ht
  rw [← hb'] at ht
  have hcd : c = d := mul_right_cancel₀ hb (congrArg Prod.snd ht)
  rw [hk,hcd,blade_smul _ _ _ ha]

lemma blade_not_row {x : V K} (hx : x ≠ 1) {h : D F} {c s : K}
    (hm : x ∈ blade L h c) (hn : x ∈ row L s) : False := by
  obtain ⟨b,rfl⟩ := (mem_blade L).mp hm
  obtain ⟨k,he⟩ := (mem_row L).mp hn
  obtain ⟨a,_,ht,_⟩ := factor hx he.symm
  rw [vertical_smul] at ht
  have hb : b = 0 := by simpa using congrArg (defect L) ht
  simp [hb] at hx

lemma row_unique {x : V K} (hx : x ≠ 1) {s t : K}
    (hm : x ∈ row L s) (hn : x ∈ row L t) : row L s = row L t := by
  obtain ⟨h,rfl⟩ := (mem_row L).mp hm
  obtain ⟨k,he⟩ := (mem_row L).mp hn
  obtain ⟨a,ha,ht,_⟩ := factor hx he.symm
  rw [vertical_smul] at ht
  have hs : s = a • t := congrArg Prod.snd ht
  rw [hs,row_smul _ _ ha]

lemma outside_unique {H : Subgroup (V K)} (hp : H ∈ parts L) {x : V K}
    (hx : x ≠ 1) (ho : ¬Inside F x) (hm : x ∈ H) : H = line x := by
  rcases hp with ⟨g,_,rfl⟩ | ⟨h,c,_,rfl⟩ | ⟨s,_,rfl⟩
  · exact (line_eq hx hm).symm
  · obtain ⟨b,hb⟩ := (mem_blade L).mp hm
    exact (ho ⟨h,_,hb⟩).elim
  · obtain ⟨h,hh⟩ := (mem_row L).mp hm
    exact (ho ⟨h,_,hh⟩).elim

theorem unique_part (x : V K) (hx : x ≠ 1) :
    ∃! H : Subgroup (V K), H ∈ parts L ∧ x ∈ H := by
  obtain ⟨H,hH,hxH⟩ := covering L x hx
  refine ⟨H,⟨hH,hxH⟩,?_⟩
  rintro J ⟨hJ,hxJ⟩
  by_cases hi : Inside F x
  · rcases hJ with ⟨g,hg,rfl⟩ | ⟨h,c,_,rfl⟩ | ⟨s,_,rfl⟩
    · exact (outside_only hg hx hxJ hi).elim
    · rcases hH with ⟨u,hu,rfl⟩ | ⟨k,d,_,rfl⟩ | ⟨t,_,rfl⟩
      · exact (outside_only hu hx hxH hi).elim
      · exact blade_unique L hx hxJ hxH
      · exact (blade_not_row L hx hxJ hxH).elim
    · rcases hH with ⟨u,hu,rfl⟩ | ⟨k,d,_,rfl⟩ | ⟨t,_,rfl⟩
      · exact (outside_only hu hx hxH hi).elim
      · exact (blade_not_row L hx hxH hxJ).elim
      · exact row_unique L hx hxJ hxH
  · exact (outside_unique L hJ hx hi hxJ).trans (outside_unique L hH hx hi hxH).symm

end Isaacs
