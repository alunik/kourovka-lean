import K1810.WreathAction
import K1810.Transfer

set_option autoImplicit false
namespace K1810
open SemidirectProduct

theorem Partner.symm {G : Type} [Group G] {B I J : Subgroup G} (h : Partner B I J) :
    Partner B J I := by
  refine ⟨h.1.symm, ?_⟩
  rw [← h.1]
  exact fun A hA j hj i hi => (h.2 A hA i hi j hj).symm

variable {T Λ E P : Type} [Group T] [Group P] [MulAction P Λ] [MulAction P E]
variable [IsSimpleGroup T] [Group.IsPerfect T] [Finite T] [Finite Λ] [Finite P] [Finite E]

theorem orb_upper (C : Graph Λ E P) (i : Λ) :
    orb ⊤ (upper T C i) = upper T C '' {j | ∃ p : P, p • i = j} := by
  ext A
  constructor
  · rintro ⟨g,_,rfl⟩
    exact ⟨_,⟨g.right.right,rfl⟩,(act_upper g i).symm⟩
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨inr (inr p), Subgroup.mem_top _, act_upper _ i⟩

theorem three_upper (C : Graph Λ E P) (i : Λ) :
    Three (orb ⊤ (upper T C i)) ↔ Three {j | ∃ p : P, p • i = j} := by
  rw [orb_upper]
  exact three_transfer _ _ (upper_inj T C).injOn

theorem good_wreath (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    [Group.IsSolvable P] (C : Graph Λ E P)
    (h : ∀ e, C.src e ≠ C.dst e ∧ Three {i | ∃ p : P, p • C.src e = i} ∧
      ∃ p : P, p • C.src e = C.dst e) : Good (W T C) := by
  intro B I hB hI _ _ hm _
  obtain ⟨e,t,rfl,hI'⟩ := moves_wreath hB hI hm
  obtain ⟨hne,hthree,hmem⟩ := h e
  have h3 := (three_upper (T := T) C (C.src e)).mpr hthree
  have hd : upper T C (C.dst e) ∈ orb ⊤ (upper T C (C.src e)) := by
    rw [orb_upper]
    exact ⟨_,hmem,rfl⟩
  rcases hI' with rfl | rfl
  · exact ⟨h3,_,hd,partner_src_dst hne t⟩
  · exact ⟨by rwa [orb_eq hd],_,orb_symm hd,(partner_src_dst hne t).symm⟩

theorem wreath_obstruction (C : Graph Λ E P) (e : E) (hne : C.src e ≠ C.dst e)
    (hbad : ¬ Three {i | ∃ p : P, p • C.src e = i})
    (hmove : ∃ p : P, p • C.src e ≠ C.src e)
    {H : Type} [Group H] (f : W T C →* H) (hf : Function.Surjective f) (hgood : Good H) :
    ((factor T (e, (1:T))).map inl).map f = ⊥ := by
  by_contra hn
  obtain ⟨p,hp⟩ := hmove
  have hm : Moves ⊤ (upper T C (C.src e)) := by
    refine ⟨inr (inr p), Subgroup.mem_top _, ?_⟩
    rw [act_upper]
    exact (upper_inj T C).ne hp
  have ht := good_lift f hf hgood (lower_vert C (e,(1:T))) (upper_vert C (C.src e))
    hn (moves_src hne (1:T)) hm
  exact hbad ((three_upper C _).mp ht.1)

end K1810
