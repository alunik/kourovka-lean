import Kourovka1324.PeelTopology

open Filter Topology Set
noncomputable section
namespace K1324.Peel
universe u
variable {G : Type u} [TopologicalSpace G]

/-- Discrete clopen neighborhoods of a family of centers. -/
structure Family (C : Set G) where
  V : G → Set G
  clopen : ∀ t ∈ C, IsClopen (V t)
  self : ∀ t ∈ C, t ∈ V t
  disc : ∀ z : G, ∃ N ∈ 𝓝 z, ∀ x ∈ C, ∀ y ∈ C,
    (N ∩ V x).Nonempty → (N ∩ V y).Nonempty → x = y

namespace Family
variable {C : Set G} (A : Family C)

def union : Set G := {x | ∃ t ∈ C, x ∈ A.V t}

theorem closed : IsClosed A.union :=
  peelClosed (fun x hx => (A.clopen x hx).isClosed) A.disc

def shrink (U : G → Set G) (hc : ∀ t ∈ C, IsClopen (U t))
    (hs : ∀ t ∈ C, t ∈ U t) (h : ∀ t ∈ C, U t ⊆ A.V t) : Family C where
  V := U
  clopen := hc
  self := hs
  disc := by
    intro z
    obtain ⟨N,hn,hu⟩ := A.disc z
    refine ⟨N,hn,?_⟩
    rintro x hx y hy ⟨v,hv,hv'⟩ ⟨w,hw,hw'⟩
    exact hu x hx y hy ⟨v,hv,h x hx hv'⟩ ⟨w,hw,h y hy hw'⟩

variable [Group G]

open Classical in
def center (x : G) : G := if h : ∃ t ∈ C, x ∈ A.V t then h.choose else 1

theorem inside {x t : G} (ht : t ∈ C) (hx : x ∈ A.V t) : A.center x = t := by
  have h : ∃ t ∈ C, x ∈ A.V t := ⟨t,ht,hx⟩
  unfold center
  rw [dite_eq_left h]
  obtain ⟨N,hn,hu⟩ := A.disc x
  exact hu _ h.choose_spec.1 _ ht ⟨x,mem_of_mem_nhds hn,h.choose_spec.2⟩
    ⟨x,mem_of_mem_nhds hn,hx⟩

theorem outside {x : G} (h : x ∉ A.union) : A.center x = 1 := by
  unfold center
  exact dite_eq_right h

theorem near [IsTopologicalGroup G] (x : G) :
    ∀ᶠ y in 𝓝 (1 : G), A.center (x*y) = A.center x := by
  have h : Continuous fun y : G => x*y := continuous_const.mul continuous_id
  refine h.continuousAt.preimage_mem_nhds (t := {z | A.center z = A.center x}) ?_
  simp only [mul_one]
  by_cases hx : x ∈ A.union
  · obtain ⟨t,ht,hx⟩ := hx
    exact mem_of_superset ((A.clopen t ht).isOpen.mem_nhds hx)
      (fun _ hz => (A.inside ht hz).trans (A.inside ht hx).symm)
  · exact mem_of_superset (A.closed.isOpen_compl.mem_nhds hx)
      (fun _ hz => (A.outside hz).trans (A.outside hx).symm)

theorem inverse (hC : ∀ t ∈ C, t⁻¹ ∈ C)
    (hi : ∀ t ∈ C, ∀ x ∈ A.V t, x⁻¹ ∈ A.V t⁻¹) (x : G) :
    A.center x⁻¹ = (A.center x)⁻¹ := by
  by_cases hx : x ∈ A.union
  · obtain ⟨t,ht,hx⟩ := hx
    rw [A.inside ht hx, A.inside (hC t ht) (hi t ht x hx)]
  · have hx' : x⁻¹ ∉ A.union := by
      rintro ⟨t,ht,hy⟩
      exact hx ⟨_,hC t ht,by simpa only [inv_inv] using hi t ht _ hy⟩
    rw [A.outside hx', A.outside hx, inv_one]

/-- First separate all nonidentity centers from the identity. Their closed
union then leaves room at the identity for every later residual. -/
theorem away [IsTopologicalGroup G] [T2Space G] (cov : Covered (Set.univ : Set G))
    {S : Set G} (hs : Expanded S) (hc : C ⊆ S) (hne : (1 : G) ∉ C) :
    ∃ A : Family C, (1 : G) ∉ A.union := by
  obtain ⟨U,ho,hd⟩ := hs
  have ex (t : G) (ht : t ∈ C) :
      ∃ V, IsClopen V ∧ t ∈ V ∧ V ⊆ U t ∩ ({1} : Set G)ᶜ := by
    have h := ho t (hc ht)
    have h' : t ≠ 1 := fun he => hne (he ▸ ht)
    exact peelClopen cov (inter_mem (h.1.mem_nhds h.2)
      (isClosed_singleton.isOpen_compl.mem_nhds h'))
  choose! V hv hv' hsub using ex
  have disc : ∀ z : G, ∃ N ∈ 𝓝 z, ∀ x ∈ C, ∀ y ∈ C,
      (N ∩ V x).Nonempty → (N ∩ V y).Nonempty → x = y := by
    intro z
    obtain ⟨N,hn,hu⟩ := hd z
    refine ⟨N,hn,?_⟩
    rintro x hx y hy ⟨v,hv,hv'⟩ ⟨w,hw,hw'⟩
    exact hu _ (hc hx) _ (hc hy) ⟨v,hv,(hsub x hx hv').1⟩ ⟨w,hw,(hsub y hy hw').1⟩
  refine ⟨⟨V,hv,hv',disc⟩, ?_⟩
  rintro ⟨t,ht,h⟩
  exact (hsub t ht h).2 rfl

end Family
end K1324.Peel
