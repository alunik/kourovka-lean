import Mader.Layers
import Mader.Matrix
import Mader.Reduced
set_option autoImplicit false
universe u
namespace Mader
variable {A : Type u} [AddCommGroup A] {p : ℕ}

private def rightMul (x : Seq A) : Seq A →+ Seq A where
  toFun r i := (r i).comp (x i)
  map_zero' := by ext i a; rfl
  map_add' := by intros; ext i a; rfl

theorem exclude_common (hp : p.Prime) (s : SocleTest p A) (t : TopTest p A) :
    ¬ Common p A := by
  intro hc
  obtain ⟨h,he,hp0,hn,hf⟩ := reduced_map hc
  have hs0 : OnSocle p (0 : Op A) := fun _ _ => rfl
  have ht0 : OnTop p (0 : Op A) := fun a => ⟨0, by simp⟩
  by_cases hb : ∀ x : Seq A, (∀ i, OnSocle p (x i)) → h x = 0
  · exact not_trace hs0 s ⟨h,he,hp0,hn,hf,hb⟩
  push Not at hb
  obtain ⟨x,hx,hnx⟩ := hb
  have kill : ∀ z : Seq A, (∀ i, LayerZero p (z i)) → h z = 0 := by
    intro z hz
    choose g hg using fun i => layer_divisible hp (z i) (hz i)
    have eq : z = p • g := funext hg
    rw [eq,map_nsmul,hp0]
  let m := h.comp (rightMul x)
  have me : Equivariant m := fun g r => he g (rightMul x r)
  have mt : ∀ r : Seq A, (∀ i, OnTop p (r i)) → m r = 0 := by
    intro r hr
    apply kill (rightMul x r)
    intro i
    refine ⟨?_, fun a => hr i (x i a)⟩
    intro a ha
    change r i (x i a) = 0
    rw [hx i a ha,map_zero]
  apply not_trace ht0 t
  refine ⟨m,me,?_,hnx,?_,mt⟩
  · intro r
    refine ⟨hp0 _,?_⟩
    intro g hg
    rw [← me]
    exact mt _ (fun i a => hg (r i a))
  · rintro r ⟨N,hN⟩
    apply hf (rightMul x r)
    refine ⟨N,?_⟩
    intro n hle
    ext a
    change r n (x n a) = 0
    rw [hN n hle]
    rfl

end Mader
