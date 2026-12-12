import K914.CoprimeSections

/-! # A coprime action on a group with factorized point stabilizers

The proof works for arbitrary finite groups of order prime to p. It uses
a p-invariant Sylow subgroup for a prime dividing the index of the
equalizer of two actions. In a minimal counterexample this Sylow subgroup
must be the whole group, so its nontrivial center supplies an invariant
abelian normal subgroup.
-/

namespace K914
namespace Coprime

open scoped Pointwise
open MulAction

variable {p : ℕ} [Fact p.Prime] {P W : Type*} [Group P] [Group W]

private lemma invariant_sylow [Finite W] (hP : IsPGroup p P)
    (hW : ¬ p ∣ Nat.card W) (ρ : P →* MulAut W) (r : ℕ) [Fact r.Prime] :
    ∃ S : Sylow r W, Stable ρ (S : Subgroup W) := by
  let : MulAction P (Sylow r W) := MulAction.compHom _ ρ
  have hnd : ¬p ∣ Nat.card (Sylow r W) := by
    let S : Sylow r W := default
    exact fun d => hW (d.trans (S.card_dvd_index.trans (S : Subgroup W).index_dvd_card))
  obtain ⟨S, hS⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (Sylow r W) hnd
  refine ⟨S, ?_⟩
  intro g w hw
  have hs : ρ g • S = S := mem_fixedPoints.mp hS g
  have hm := Subgroup.smul_mem_pointwise_smul w (ρ g) (S : Subgroup W) hw
  rw [← Sylow.pointwise_smul_def, hs] at hm
  exact hm

private lemma stable_center (ρ : P →* MulAut W) : Stable ρ (Subgroup.center W) := by
  intro g w hw
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨y, rfl⟩ := (ρ g).surjective x
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hw y]

private lemma subgroup_lt [Finite W] (N : Subgroup W) (hne : N ≠ ⊤) :
    Nat.card N < Nat.card W := by
  simpa only [Subgroup.card_top] using
    (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hne))

private lemma quotient_lt [Finite W] (N : Subgroup W) (hne : N ≠ ⊥) :
    Nat.card (W ⧸ N) < Nat.card W := by
  have hn : 1 < Nat.card N := by
    simpa only [Subgroup.card_bot] using Subgroup.card_lt_of_lt (bot_lt_iff_ne_bot.mpr hne)
  have hi : 0 < N.index := Nat.pos_of_ne_zero N.index_ne_zero
  rw [← N.index_eq_card]
  calc
    N.index = N.index * 1 := (mul_one _).symm
    _ < N.index * Nat.card N := Nat.mul_lt_mul_of_pos_left hn hi
    _ = Nat.card W := N.index_mul_card

universe v

private theorem action_induction [Finite P] (hP : IsPGroup p P) (X Y : Subgroup P)
    (hX : ∀ x ∈ X, ∀ x' ∈ X, Commute x x')
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, Commute y y')
    (hf : ∀ g : P, ∃ x ∈ X, ∃ y ∈ Y, g = x*y)
    (n : ℕ) :
    ∀ (V : Type v) [Group V] [Finite V], Nat.card V = n →
      ¬ p ∣ Nat.card V → ∀ ρ : P →* MulAut V, Split X Y ρ →
      ∀ g h : P, Commute (ρ g) (ρ h) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V instV finV hn hV ρ hs g h
    subst n
    by_contra hbad
    have hmin (N : Subgroup V) [N.Normal] (stable : Stable ρ N) : N = ⊥ ∨ N = ⊤ := by
      by_cases ht : N = ⊤
      · exact .inr ht
      left
      by_contra hb
      have hn' : ¬p ∣ Nat.card N := fun d => hV (d.trans N.card_subgroup_dvd_card)
      have hq' : ¬p ∣ Nat.card (V ⧸ N) := fun d => hV (d.trans N.card_quotient_dvd_card)
      apply hbad
      exact stable.commute_of_sub_quot hP hV g h
        (ih _ (subgroup_lt N ht) N rfl hn' stable.onSub (hs.onSub stable) g h)
        (ih _ (quotient_lt N hb) (V ⧸ N) rfl hq' stable.onQuot (hs.onQuot stable hP hV) g h)
    let D := (ρ (g*h)).toMonoidHom.eqLocus (ρ (h*g)).toMonoidHom
    have hd : D ≠ ⊤ := by
      intro ht
      apply hbad
      change ρ g * ρ h = ρ h * ρ g
      rw [← map_mul, ← map_mul]
      apply MulEquiv.ext
      intro v
      have hv : v ∈ D := by rw [ht]; exact Subgroup.mem_top _
      exact hv
    obtain ⟨r, hr, hrD⟩ := Nat.exists_prime_and_dvd (mt Subgroup.index_eq_one.mp hd)
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨S, hS⟩ := invariant_sylow hP hV ρ r
    have htop : (S : Subgroup V) = ⊤ := by
      by_contra hne
      have hc := ih _ (subgroup_lt S hne) (S : Subgroup V) rfl
        (fun d => hV (d.trans (S : Subgroup V).card_subgroup_dvd_card)) hS.onSub
        (hs.onSub hS) g h
      have hle : (S : Subgroup V) ≤ D := by
        intro v hv
        have e : hS.onSub (g*h) = hS.onSub (h*g) := by rw [map_mul, map_mul, hc.eq]
        exact congrArg Subtype.val (DFunLike.congr_fun e (⟨v,hv⟩ : (S : Subgroup V)))
      exact S.not_dvd_index (hrD.trans (Subgroup.index_dvd_of_le hle))
    have hpV : IsPGroup r V := by
      apply IsPGroup.iff_card.mpr
      have hc := IsPGroup.iff_card.mp S.isPGroup
      rwa [htop, Subgroup.card_top] at hc
    have : Nontrivial V := by
      by_contra! ht
      exact hbad (show ρ g * ρ h = ρ h * ρ g from MulEquiv.ext (fun _ => Subsingleton.elim _ _))
    have hcenter : Subgroup.center V = ⊤ :=
      (hmin _ (stable_center ρ)).resolve_left (ne_of_gt hpV.bot_lt_center)
    let : CommGroup V := { instV with
      mul_comm := by
        intro x y
        have hy : y ∈ Subgroup.center V := by rw [hcenter]; exact Subgroup.mem_top _
        exact Subgroup.mem_center_iff.mp hy x }
    exact hbad (abelian_action hP hV X Y hX hY hf ρ hs (fun N st => hmin N st) g h)

end Coprime

/-- If a finite p-group is a product of two abelian subgroups and acts on
a finite group of order prime to p with factorized point stabilizers, its
image in the automorphism group is abelian. -/
theorem coprime_action {p : ℕ} [Fact p.Prime] {P W : Type*}
    [Group P] [Finite P] [Group W] [Finite W]
    (hP : IsPGroup p P) (hW : ¬ p ∣ Nat.card W) (X Y : Subgroup P)
    (hX : ∀ x ∈ X, ∀ x' ∈ X, Commute x x')
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, Commute y y')
    (hf : ∀ g : P, ∃ x ∈ X, ∃ y ∈ Y, g = x*y)
    (ρ : P →* MulAut W)
    (hst : ∀ x ∈ X, ∀ y ∈ Y, ∀ w : W, ρ (x*y) w = w → ρ x w = w ∧ ρ y w = w)
    (g h : P) : Commute (ρ g) (ρ h) :=
  Coprime.action_induction hP X Y hX hY hf _ W rfl hW ρ hst g h

end K914
