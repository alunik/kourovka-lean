import K1939.PrimeAction
import K1939.Closure
set_option autoImplicit false
open scoped commutatorElement
open Subgroup
namespace K1939
variable {G : Type} [Group G] [Finite G]

theorem quiet_of_super (h : Super G) {A D : Subgroup G} (s : Slice ⊤ A D)
    (p : Pattern ⊤ A D) : Quiet ⊤ A D := by
  have ha : A.Normal := normalizer_eq_top_iff.mp (top_le_iff.mp s.na)
  intro x _ y _
  have step (B : Subgroup G) (hd : B.Normal) (hb : D ≤ B) (ba : B ≤ A) :
      Fixes A B ⁅x,y⁆ := by
    induction B using WellFoundedGT.induction with
    | ind B ih =>
      rcases ba.eq_or_lt with rfl | lt
      · intro u hu
        exact B.mul_mem (ha.conj_mem u hu _) (B.inv_mem hu)
      obtain ⟨M,hm,lb,ma,hp⟩ := h B A hd ha lt
      have s' : Slice ⊤ A B :=
        ⟨ba, le_top, s.na, le_normalizer_of_normal,
         fun a ha' u hu => hb (s.ab a ha' u hu), fun a ha' => hb (s.five a ha')⟩
      exact s'.fixes_of_layers trivial (ih M lb hm (hb.trans lb.le) ma)
        (prime_action hm hd hp x y) (fun a ha' => hb (p.fourth _ trivial a ha'))
  exact step D (normalizer_eq_top_iff.mp (top_le_iff.mp s.nd)) le_rfl s.da

theorem prime_of_outside (hc : Critical F G) (h : ¬ TwoFive G) :
    (Nat.card G).Prime := by
  unfold TwoFive at h
  push Not at h
  obtain ⟨p,hp,hd,h2,h5⟩ := h
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p (hp := ⟨hp⟩) hd
  have cg : Nat.card (zpowers g) = p := by rw [Nat.card_zpowers, hg]
  have eq : zpowers g = ⊤ := by
    by_contra hn
    exact ((hc.2 _ hn).1 p hp (dvd_of_eq cg.symm)).elim h2 h5
  rw [eq, Subgroup.card_top] at cg
  rwa [cg]
end K1939
