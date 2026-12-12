import K855.LawCode
import K855.DetectBase

noncomputable section
namespace K855.Word
universe u
open scoped Classical
open FreeGroup

variable {T P : Type u} [Group T] [Group P]

/-- Realize a finitely indexed assignment by finite-support lamps at inverse sites. -/
theorem realize {w : FreeGroup ℕ} {g : ℕ → T} (ρ : ℕ → P)
    (hf : lift ρ (mk (coded (tagged g 1 w.toWord))) ≠ 1)
    (U : Subgroup P) (hu : ∀ i < w.toWord.length, ρ i ∈ U) :
    ∃ f : ℕ → ↥(RestrictedWreath U T), lift f w ≠ 1 := by
  let L := tagged g 1 w.toWord
  let S := alphabet L
  have hb (p) (hp : p ∈ S) : index S p < w.toWord.length :=
    lt_of_lt_of_le (index_lt S hp) (by simpa [S,L] using alphabet_le L)
  let lamp (p : ℕ × T) : U :=
    if h : p ∈ S then ⟨ρ (index S p),hu _ (hb p h)⟩ else 1
  let f (a : ℕ) (t : T) := lamp (a,t⁻¹)
  have fin (a) : {t | f a t ≠ 1}.Finite := by
    apply (S.finite_toSet.image (fun p => p.2⁻¹)).subset
    intro t ht
    have hp : (a,t⁻¹) ∈ S := by
      by_contra ne
      exact ht (by simp [f,lamp,ne])
    exact ⟨(a,t⁻¹),hp,inv_inv _⟩
  let r : ℕ → ↥(RestrictedWreath U T) := fun a => ⟨⟨f a,g a⟩,fin a⟩
  refine ⟨r,?_⟩
  intro e
  have er : lift (fun a => (⟨f a,g a⟩ : U ≀ᵣ T)) w = 1 := by
    have er' : (RestrictedWreath U T).subtype (lift r w) = 1 := by rw [e, _root_.map_one]
    rw [lift_comp] at er'
    exact er'
  have ev := tagged_eval f g 1 1 w.toWord
  rw [mk_toWord, er] at ev
  have h1 : lift (fun p : ℕ × T => f p.1 (p.2⁻¹ * 1)) (mk L) = 1 := ev.symm
  apply hf
  have h2 : U.subtype (lift (fun p : ℕ × T => f p.1 (p.2⁻¹ * 1)) (mk L)) = 1 := by
    rw [h1, _root_.map_one]
  rw [lift_comp] at h2
  refine Eq.trans ?_ h2
  change lift ρ (mk (coded L)) = _
  simp only [lift_mk, coded, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  have hm : p.1 ∈ S := mem_alphabet hp
  simp [f,lamp,hm,S]

end K855.Word
