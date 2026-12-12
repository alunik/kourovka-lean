import K2085.AttachBase
import K2085.RegularAction
import K2085.RegularQuot

set_option autoImplicit false
noncomputable section
namespace K2085
namespace Regular

open FreeGroup

variable {α G : Type} [Group G] {w : Word α} {N : ℕ} (f : FreeGroup α →* G)

private def tail (i : Phase w) := f (tailPre w i)
private def loopAt (i : Phase w) := f (mk (turnWord w i))

private theorem loop_conj (i : Phase w) :
    loopAt f i = (tail f i)⁻¹ * f (mk w) * tail f i := by
  rw [loopAt, turn_conj, _root_.map_mul, _root_.map_mul, _root_.map_inv]
  rfl

private theorem tail_track (u : G) (i : Phase w) :
    track w f (StateAt w (rightPerm f) u i) =
      QuotientGroup.mk (u * (tail f i)⁻¹) := by
  have h : mk (w.take (i.val+1)) = pre w i * mk [rhs w i] := by
    rw [pre, mul_mk, ← List.take_concat_get' _ _ i.isLt]
    rfl
  unfold track StateAt tail tailPre offset
  dsimp only
  cases hs : (rhs w i).2 with
  | true => simp only [↓reduceIte, pre]
  | false =>
    have hx : mk [rhs w i] = (FreeGroup.of (rhs w i).1)⁻¹ := by
      generalize rhs w i = y at hs ⊢
      rcases y with ⟨x, _ | _⟩
      · rfl
      · contradiction
    simp only [Bool.false_eq_true, ↓reduceIte, h, hx, _root_.map_mul, _root_.map_inv, mul_inv_rev,
      inv_inv, rightPerm, Equiv.coe_mulRight, mul_assoc]

private theorem distinct [Fintype G] (hf : Separates w N f) (x : α) (u : G) :
    Function.Injective (fun j : AtGen w x => track w f (StateAt w (rightPerm f) u j.val)) := by
  intro i j he
  dsimp only at he
  rw [tail_track, tail_track] at he
  obtain ⟨k, hk⟩ := coset_eq _ _ _ he
  have hh : (tail f i.val)⁻¹ * f (mk w) ^ k = (tail f j.val)⁻¹ := by
    apply mul_left_cancel (a := u)
    rwa [← mul_assoc]
  have hloop : loopAt f i.val = loopAt f j.val := by
    have ht : tail f j.val = ((tail f i.val)⁻¹ * f (mk w) ^ k)⁻¹ := by rw [hh, inv_inv]
    rw [loop_conj, loop_conj, ← hh, ht]
    group
  by_contra hn
  have h := hf.apart i.val j.val (i.property.trans j.property.symm)
    (fun e => hn (Subtype.ext e)) 0 (Nat.zero_le _)
  apply h
  change Commute (loopAt f i.val ^ 1) (loopAt f j.val)
  rw [pow_one, hloop]

private def point (q : G) (i : Phase w) (k : ℕ) := q * f (mk w) ^ k * tail f i

private theorem point_ne (hf : Separates w N f) (q : G) (i : Phase w)
    {k l : Fin N} (hkl : k.val < l.val) : point f q i k.val ≠ point f q i l.val := by
  intro he
  have hp : f (mk w) ^ k.val = f (mk w) ^ l.val :=
    mul_left_cancel (mul_right_cancel he)
  let d := l.val - k.val - 1
  have hd : l.val = k.val + (d+1) := by dsimp [d]; omega
  apply hf.long d (by dsimp [d]; omega)
  rw [hd, pow_add] at hp
  exact (mul_eq_left.mp hp.symm)

private theorem pow_conj' (x g : G) (n : ℕ) :
    (x⁻¹ * g * x) ^ n = x⁻¹ * g ^ n * x := by
  simpa only [inv_inv] using (conj_pow (a := x⁻¹) (b := g) (i := n))

private theorem point_track_ne [Fintype G] (hf : Separates w N f) (q : G)
    (i j : Phase w) (hgen : (rhs w i).1 = (rhs w j).1) (hne : i ≠ j)
    {k l : Fin N} (hkl : k.val < l.val) :
    track w f (StateAt w (rightPerm f) (point f q i k.val) j) ≠
      track w f (StateAt w (rightPerm f) (point f q i l.val) j) := by
  intro he
  rw [tail_track, tail_track] at he
  obtain ⟨m, hm⟩ := coset_eq _ _ _ he
  let d := l.val - k.val - 1
  have hd : l.val = k.val + (d+1) := by dsimp [d]; omega
  have hri : point f q i l.val = point f q i k.val * loopAt f i ^ (d+1) := by
    rw [hd, point, point, loop_conj, pow_conj', pow_add]
    group
  have hrj : point f q i l.val = point f q i k.val * loopAt f j ^ m := by
    calc
      _ = (point f q i l.val * (tail f j)⁻¹) * tail f j := by group
      _ = _ := by rw [← hm, loop_conj, pow_conj']; group
  have hh := mul_left_cancel (hri.symm.trans hrj)
  apply hf.apart i j hgen hne d (by dsimp [d]; omega)
  change Commute (loopAt f i ^ (d+1)) (loopAt f j)
  rw [hh]
  exact (Commute.refl _).pow_left _

private theorem many [Fintype G] (hf : Separates w N f) (x : α) (i : AtGen w x)
    (a : Tracks w f) :
    ∃ e : Fin N ↪ G, (∀ k, track w f (StateAt w (rightPerm f) (e k) i.val) = a) ∧
      ∀ j : AtGen w x, j ≠ i →
        Function.Injective (fun k => track w f (StateAt w (rightPerm f) (e k) j.val)) := by
  obtain ⟨q,rfl⟩ := QuotientGroup.mk_surjective a
  have inj : Function.Injective (fun k : Fin N => point f q i.val k.val) := by
    intro k l h
    rcases lt_trichotomy k.val l.val with hlt | heq | hgt
    · exact (point_ne f hf q i.val hlt h).elim
    · exact Fin.ext heq
    · exact (point_ne f hf q i.val hgt h.symm).elim
  refine ⟨⟨_, inj⟩, ?_, ?_⟩
  · intro k
    rw [tail_track]
    change QuotientGroup.mk (point f q i.val k.val * (tail f i.val)⁻¹) = _
    rw [point, mul_inv_cancel_right]
    exact QuotientGroup.mk_mul_of_mem _
      ((Subgroup.zpowers (f (mk w))).pow_mem (Subgroup.mem_zpowers _) _)
  · intro j hj k l h
    have hsep : ∀ {k l : Fin N}, k.val < l.val →
        track w f (StateAt w (rightPerm f) (point f q i.val k.val) j.val) ≠
        track w f (StateAt w (rightPerm f) (point f q i.val l.val) j.val) :=
      fun hlt => point_track_ne f hf q i.val j.val
        (i.property.trans j.property.symm) (fun he => hj (Subtype.ext he.symm)) hlt
    rcases lt_trichotomy k.val l.val with hlt | heq | hgt
    · exact (hsep hlt h).elim
    · exact Fin.ext heq
    · exact (hsep hgt h.symm).elim

theorem regular_of_separates [Fintype G] [Fintype (Tracks w f)]
    (hne : w ≠ []) (ho : Odd (Fintype.card G)) (hf : Separates w N f) :
    Nonempty (AttachRegular w N G (Tracks w f)) := by
  let i : Phase w := ⟨0, List.length_pos_iff.mpr hne⟩
  exact ⟨⟨rightPerm f, track w f, track_onto w f hne, track_orbit w f, track_odd w f ho,
    distinct f hf, (rhs w i).1, ⟨i,rfl⟩, many f hf _ ⟨i,rfl⟩⟩⟩

end Regular

/-- A regular cover of odd track count with distinct incidences and arbitrarily
many prescribed choices on each track. -/
theorem has_regular {α : Type} [Fintype α] (w : Word α) (hne : w ≠ [])
    (hcy : FreeGroup.IsCyclicallyReduced w) (hroot : RootFree (FreeGroup.mk w)) :
    HasRegular w := by
  classical
  intro N
  obtain ⟨G, gG, ft, ho, f, hf⟩ := Regular.separating_group w hne hcy hroot N
  let : Fintype (Regular.Tracks w f) := Fintype.ofFinite _
  exact ⟨G, Regular.Tracks w f, ft, inferInstance, Regular.regular_of_separates f hne ho hf⟩

end K2085
