import K345.Group
import K345.Finite
import K345.Radical

namespace K345
noncomputable section
open Subgroup

def atStage (U : Subgroup G) (i : ℕ) : Subgroup (MU (sz i)) :=
  (U.comap (put i)).map (ut (sz i)).subtype

theorem atStage_mem {U : Subgroup G} {i : ℕ} (x : Stage i) :
    x.val ∈ atStage U i ↔ put i x ∈ U := by
  constructor
  · rintro ⟨y,hy,he⟩
    have eq : y = x := Subtype.ext he
    exact eq ▸ (show put i y ∈ U from hy)
  · exact fun hx => ⟨x,hx,rfl⟩

theorem chain_atStage {d : ℕ} {U V : Subgroup G} (h : Chain d U V) (i : ℕ) :
    Chain d (atStage U i) (atStage V i) :=
  imageChain _ (preimageChain (put i) h)

theorem top_atStage (i : ℕ) : atStage ⊤ i = ut (sz i) := by
  rw [atStage, Subgroup.comap_top, Subgroup.map_top, Subgroup.range_subtype]

theorem N_atStage (i : ℕ) : atStage N i = ev (sz i) := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.property, (mem_N a).mp ha⟩
  · intro hx
    exact ⟨⟨x,hx.1⟩,(mem_N _).mpr hx.2,rfl⟩

theorem global_deep
    (finite_deep : ∀ d : ℕ, ∃ r : ℕ, ∀ (n : ℕ) (S : Subgroup (MU n)),
      Chain d S (ev n) → ∀ x ∈ S.lowerCentralSeries r, ∃ y ∈ S, y^2=x)
    (d : ℕ) (U : Subgroup G) (hc : Chain d U N) :
    ∃ r : ℕ, ∀ x ∈ U.lowerCentralSeries r, ∃ y ∈ U, y^2=x := by
  obtain ⟨r,hr⟩ := finite_deep d
  refine ⟨r,?_⟩
  intro x hx
  obtain ⟨i,a,ha,rfl⟩ := finite_character diagStep U r hx
  have hi := chain_atStage hc i
  rw [N_atStage] at hi
  have hu : a.val ∈ (atStage U i).lowerCentralSeries r := by
    rw [atStage, ← Subgroup.map_lowerCentralSeries]
    exact ⟨a,ha,rfl⟩
  obtain ⟨_,⟨b,hb,rfl⟩,he⟩ := hr _ _ hi _ hu
  have heq : b^2=a := Subtype.ext (by rw [Subgroup.coe_pow]; exact he)
  exact ⟨put i b,hb,by rw [← map_pow,heq]⟩

theorem in_global_term (P : Subgroup G) (i r : ℕ) {z : MU (sz i)}
    (hz : z ∈ (atStage P i).lowerCentralSeries r) :
    ∃ b : Stage i, b.val = z ∧ put i b ∈ P.lowerCentralSeries r := by
  rw [atStage, ← Subgroup.map_lowerCentralSeries] at hz
  obtain ⟨b,hb,rfl⟩ := hz
  refine ⟨b,rfl,?_⟩
  have hm : put i b ∈ ((P.comap (put i)).lowerCentralSeries r).map (put i) := ⟨b,hb,rfl⟩
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_comap_eq] at hm
  exact lowerCentralSeries_mono r inf_le_right hm

end
end K345
