import K855.Base
noncomputable section
namespace K855
universe u
open scoped Classical
variable {G H K : Type u} [Group G] [Group H] [Group K] {A B : QVar.{u}}

theorem mem_res {x : G} : x ∈ res A G ↔
    ∀ (Y : Type u) [Group Y], A Y → ∀ f : G →* Y, f x = 1 := by
  simp only [res, Subgroup.mem_iInf, MonoidHom.mem_ker]

theorem res_map (f : G →* H) {x : G} (hx : x ∈ res A G) : f x ∈ res A H := by
  rw [mem_res] at *
  intro Y _ hY g
  exact hx Y hY (g.comp f)

instance res_normal (A : QVar.{u}) (G : Type u) [Group G] : (res A G).Normal :=
  ⟨fun x hx g => res_map (MulAut.conj g).toMonoidHom hx⟩

def Pattern (D : QVar.{u}) : Prop :=
  ∃ (P : Type u) (_ : Group P) (s t : Finset P), D P ∧ s.Nonempty ∧ Disjoint s t ∧
    ∀ (X : Type u) [Group X] (x : X),
      (⟨fun z => if z ∈ s then x else if z ∈ t then x⁻¹ else 1, 1⟩ : X ≀ᵣ P) ∈ res D (X ≀ᵣ P)
end K855
