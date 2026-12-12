import K2085.AttachOdd
import K2085.AttachTracks

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085
open Attach

/-- Attach finitely many regular covers, preserve the marked path, and
choose ordinary-track edges with room to avoid prescribed supports. -/
theorem rich_of_regular {α V : Type} [Fintype α] [Fintype V] (w : Word α)
    (hne : w ≠ []) (hg : Good w (fun _ => True)) (S : Seed w V) (hq : HasRegular w) :
    ∃ U I : Type, ∃ _ : Fintype U, ∃ _ : Fintype I, Nonempty (Rich w U I) := by
  obtain ⟨Q,J,fQ,fJ,⟨R⟩⟩ := hq (bound w)
  have hJ : 0 < Fintype.card J := by
    obtain ⟨n,hn⟩ := R.odd
    omega
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hJ
  obtain ⟨⟨q,_⟩,_⟩ := R.onto b
  let _ : Fintype (Labels (joinedWindow S R q hne hg)) := Fintype.ofFinite _
  exact Pieces.with_odd (glued S R q hne hg) hg

end K2085
