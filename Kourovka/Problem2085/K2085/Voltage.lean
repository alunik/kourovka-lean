import K2085.VoltageProof
import K2085.Sync

set_option autoImplicit false
noncomputable section
namespace K2085

theorem join_tracks {α V I : Type} [Fintype α] [Fintype V] [Fintype I]
    (w : Word α) (R : Rich w V I) :
    ∃ U : Type, ∃ _ : Fintype U, ∃ Y : Window w U, Joined w U Y :=
  Voltage.join_with_sync (@exists_sync) w R

end K2085
