import K62.Separation

/-! A principal witness characterizes the stronger property of nonempty joins. -/
set_option autoImplicit false
namespace K62
open Subgroup
universe u

def AllJoins (G : Type u) [Group G] : Prop :=
  ∀ S : Set (Subgroup G), S.Nonempty → (∀ B ∈ S, Closed B) → Closed (sSup S)

variable {G Q A : Type u} [Group G] [Group Q] [CommGroup A]
variable {N : Q → Set Q} {f : Q → Q → A}

theorem vertex_iff_all (hf : Fits N f) (m : Model G f) :
    Vertex N ↔ AllJoins G := by
  obtain ⟨π,r⟩ := graphMap_of_model hf m
  constructor
  · intro h S hne hcl
    change twice _ = _
    refine le_antisymm ?_ (subset_twice _)
    intro g hg
    by_contra ng
    let H := (sSup S).map π
    obtain ⟨B,hB⟩ := hne
    have out : π g ∉ H := by
      have he : H.comap π = sSup S :=
        comap_map_eq_self ((r.kernel (hcl B hB)).trans (le_sSup hB))
      intro hh
      exact ng (he ▸ (show g ∈ H.comap π from hh) : g ∈ sSup S)
    obtain ⟨z,hz,ht⟩ := h H (π g) out
    obtain ⟨w,rfl⟩ := r.1 z
    have hall : sSup S ≤ centralizer ({w} : Set G) := by
      apply sSup_le
      intro C hc t htc
      refine mem_centralizer_iff.mpr ?_
      rintro _ rfl'
      obtain rfl : _ = w := Set.mem_singleton_iff.mp rfl'
      by_contra hwt
      obtain ⟨y,hy,hn⟩ := ht _ ((r.2 _ _).mpr hwt)
      obtain ⟨v,rfl⟩ := r.1 y
      have hv : v ∈ twice (C : Set G) :=
        (r.mem_twice _ _).mpr fun _ hx => ⟨π t, ⟨t,htc,rfl⟩, hn hx⟩
      have he : twice (C : Set G) = C := hcl C hc
      rw [he] at hv
      exact hy (mem_map.mpr ⟨v,le_sSup hc hv,rfl⟩)
    apply (r.2 _ _).mp hz
    apply Eq.symm
    apply mem_centralizer_iff.mp hg
    exact mem_centralizer_iff.mpr fun t ht' =>
      (mem_centralizer_iff.mp (hall ht') w rfl).symm
  · intro h H x hx
    let S := {B : Subgroup G | Closed B ∧ B ≤ H.comap π}
    have ne : S.Nonempty := r.bottom hf.2.1 H
    have hb := h S ne (fun _ hB => hB.1)
    have hl : sSup S ≤ H.comap π := sSup_le fun _ hB => hB.2
    obtain ⟨z,hz,hn⟩ := r.of_outside hx hb hl
    refine ⟨z,hz,?_⟩
    intro t ht
    by_contra n
    obtain ⟨w,rfl⟩ := r.1 t
    have hs : twice {w} ∈ S := by
      refine ⟨closed_twice _, ?_⟩
      intro v hv
      by_contra ho
      refine n ⟨π v, ho, ?_⟩
      intro u hu
      obtain ⟨_, ⟨a,ha,rfl⟩,hu'⟩ := (r.mem_twice _ _).mp hv hu
      obtain rfl : a = w := Set.mem_singleton_iff.mp ha
      exact hu'
    exact hn ⟨π w, ⟨w,le_sSup hs (subset_twice {w} rfl),rfl⟩,graph_symm hf ht⟩

end K62
