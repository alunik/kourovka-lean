import K516.Basic

/-! Binary free products, their reduced-word induction principle and embeddings. -/

noncomputable section
namespace K516

abbrev CP (L X : Type) [Group L] [Group X] := Monoid.Coprod L X

namespace CP

variable {L X Y Z H : Type} [Group L] [Group X] [Group Y] [Group Z] [Group H]

abbrev left (L X : Type) [Group L] [Group X] : L →* CP L X := Monoid.Coprod.inl
abbrev right (L X : Type) [Group L] [Group X] : X →* CP L X := Monoid.Coprod.inr

abbrev lift (f : L →* H) (g : X →* H) : CP L X →* H := Monoid.Coprod.lift f g

@[simp] theorem lift_left (f : L →* H) (g : X →* H) (l : L) :
    lift f g (left L X l) = f l := rfl

@[simp] theorem lift_right (f : L →* H) (g : X →* H) (x : X) :
    lift f g (right L X x) = g x := rfl

theorem hom_ext {f g : CP L X →* H} (hl : ∀ l, f (left L X l) = g (left L X l))
    (hr : ∀ x, f (right L X x) = g (right L X x)) : f = g :=
  Monoid.Coprod.hom_ext (MonoidHom.ext hl) (MonoidHom.ext hr)

theorem left_injective (L X : Type) [Group L] [Group X] :
    Function.Injective (left L X) := Monoid.Coprod.inl_injective

theorem right_injective (L X : Type) [Group L] [Group X] :
    Function.Injective (right L X) := Monoid.Coprod.inr_injective

instance countable [Countable L] [Countable X] : Countable (CP L X) := by
  let : Countable (FreeMonoid (L ⊕ X)) :=
    Function.Surjective.countable FreeMonoid.ofList.surjective
  exact Function.Surjective.countable (Monoid.Coprod.mk_surjective (M := L) (N := X))

abbrev map (L : Type) [Group L] (f : X →* Y) : CP L X →* CP L Y :=
  Monoid.Coprod.map (MonoidHom.id L) f

@[simp] theorem map_left (L : Type) [Group L] (f : X →* Y) (l : L) :
    map L f (left L X l) = left L Y l := rfl

@[simp] theorem map_right (L : Type) [Group L] (f : X →* Y) (x : X) :
    map L f (right L X x) = right L Y (f x) := rfl

@[simp] theorem map_comp (L : Type) [Group L] (g : Y →* Z) (f : X →* Y) :
    map L (g.comp f) = (map L g).comp (map L f) :=
  Monoid.Coprod.hom_ext rfl rfl

@[simp] theorem map_id (L X : Type) [Group L] [Group X] :
    map L (MonoidHom.id X) = MonoidHom.id (CP L X) := Monoid.Coprod.map_id_id

/-- A reduced word allowed to start on the given side. The empty word admits either side. -/
private inductive Normal : Bool → CP L X → Prop
  | nil (i : Bool) : Normal i 1
  | l (a : L) (w : CP L X) (ha : a ≠ 1) (hw : Normal true w) :
      Normal false (left L X a * w)
  | r (b : X) (w : CP L X) (hb : b ≠ 1) (hw : Normal false w) :
      Normal true (right L X b * w)

private theorem normal (w : CP L X) : Normal false w ∨ Normal true w := by
  induction w using Monoid.Coprod.induction_on' with
  | one => exact .inl (.nil false)
  | inl_mul l w ih =>
    by_cases hl : l = 1
    · simpa [hl] using ih
    rcases ih with hw | hw
    · cases hw with
      | nil => exact .inl (.l l 1 hl (.nil true))
      | l a t _ ht =>
        change Normal false (left L X l * (left L X a * t)) ∨ _
        rw [← mul_assoc, ← map_mul]
        by_cases h : l * a = 1
        · rw [h, map_one, one_mul]
          exact .inr ht
        exact .inl (.l _ t h ht)
    · exact .inl (.l l w hl hw)
  | inr_mul x w ih =>
    by_cases hx : x = 1
    · simpa [hx] using ih
    rcases ih with hw | hw
    · exact .inr (.r x w hx hw)
    · cases hw with
      | nil => exact .inr (.r x 1 hx (.nil false))
      | r b t _ ht =>
        change Normal false (right L X x * (right L X b * t)) ∨ _
        rw [← mul_assoc, ← map_mul]
        by_cases h : x * b = 1
        · rw [h, map_one, one_mul]
          exact .inl ht
        exact .inr (.r _ t h ht)

/-- Induct on alternating products of nonidentity elements from the two factors. -/
theorem reduced_induction {P Q : CP L X → Prop}
    (left : ∀ l : L, l ≠ 1 → P (CP.left L X l))
    (right : ∀ x : X, x ≠ 1 → Q (CP.right L X x))
    (left_mul : ∀ (l : L) (w : CP L X), l ≠ 1 → Q w → P (CP.left L X l * w))
    (right_mul : ∀ (x : X) (w : CP L X), x ≠ 1 → P w → Q (CP.right L X x * w))
    (w : CP L X) : w = 1 ∨ P w ∨ Q w := by
  have aux : ∀ {i : Bool} {v : CP L X}, Normal i v → v = 1 ∨ (if i then Q v else P v) := by
    intro i v h
    induction h with
    | nil => exact .inl rfl
    | l a t ha _ ih =>
      right
      rcases ih with rfl | ht
      · simpa using left a ha
      · exact left_mul a t ha ht
    | r b t hb _ ih =>
      right
      rcases ih with rfl | ht
      · simpa using right b hb
      · exact right_mul b t hb ht
  rcases normal w with h | h
  · exact (aux h).imp_right Or.inl
  · exact (aux h).imp_right Or.inr

/- We detect the first letter of an alternating word by the standard action of
   the indexed free product on reduced words. Only the Boolean index is needed. -/
private def family (L X : Type) : Bool → Type
  | false => L
  | true => X

private instance familyMonoid (L X : Type) [Group L] [Group X] :
    ∀ i, Monoid (family L X i)
  | false => inferInstanceAs (Monoid L)
  | true => inferInstanceAs (Monoid X)

private def code (L X : Type) [Group L] [Group X] : CP L X →* Monoid.CoprodI (family L X) :=
  Monoid.Coprod.lift (Monoid.CoprodI.of (M := family L X) (i := false))
    (Monoid.CoprodI.of (M := family L X) (i := true))

open scoped Classical

private def first (w : CP L X) : Option Bool :=
  Monoid.CoprodI.Word.fstIdx (code L X w •
    (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word (family L X)))

private theorem first_one : first (1 : CP L X) = none := by
  unfold first
  rw [map_one, one_smul]
  rfl

private theorem first_cons {M : Bool → Type} [∀ i, Monoid (M i)]
    {i : Bool} (a : M i) (ha : a ≠ 1) (w : Monoid.CoprodI.Word M)
    (hw : w.fstIdx ≠ some i) : (Monoid.CoprodI.of a • w).fstIdx = some i := by
  rw [← Monoid.CoprodI.Word.cons_eq_smul (h1 := hw) (h2 := ha)]
  exact Monoid.CoprodI.Word.fstIdx_cons _ _ _ _

private theorem first_left_mul (a : L) (w : CP L X) (ha : a ≠ 1) (hw : first w ≠ some false) :
    first (left L X a * w) = some false := by
  unfold first
  rw [map_mul, mul_smul]
  exact first_cons (M := family L X) (i := false) a ha _ hw

private theorem first_right_mul (b : X) (w : CP L X) (hb : b ≠ 1) (hw : first w ≠ some true) :
    first (right L X b * w) = some true := by
  unfold first
  rw [map_mul, mul_smul]
  exact first_cons (M := family L X) (i := true) b hb _ hw

/-- A pair of embeddings induces an embedding of the binary free products. -/
theorem map_both_injective {f : L →* Y} {g : X →* Z}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Monoid.Coprod.map f g) := by
  let m := Monoid.Coprod.map f g
  have aux (w : CP L X) : w = 1 ∨ first (m w) = some false ∨ first (m w) = some true := by
    apply reduced_induction (P := fun v => first (m v) = some false)
      (Q := fun v => first (m v) = some true) _ _ _ _ w
    · intro a ha
      have he : f a ≠ 1 := fun h => ha (hf (h.trans (map_one f).symm))
      change first (left Y Z (f a)) = some false
      simpa only [mul_one] using first_left_mul (f a) (1 : CP Y Z) he (by simp [first_one])
    · intro b hb
      have he : g b ≠ 1 := fun h => hb (hg (h.trans (map_one g).symm))
      change first (right Y Z (g b)) = some true
      simpa only [mul_one] using first_right_mul (g b) (1 : CP Y Z) he (by simp [first_one])
    · intro a v ha hv
      rw [map_mul]
      exact first_left_mul (f a) (m v) (fun h => ha (hf (h.trans (map_one f).symm)))
        (by rw [hv]; decide)
    · intro b v hb hv
      rw [map_mul]
      exact first_right_mul (g b) (m v) (fun h => hb (hg (h.trans (map_one g).symm)))
        (by rw [hv]; decide)
  apply (injective_iff_map_eq_one m).mpr
  intro w hw
  simpa [hw, first_one] using aux w

theorem map_injective (L : Type) [Group L] {f : X →* Y} (hf : Function.Injective f) :
    Function.Injective (map L f) :=
  map_both_injective (f := MonoidHom.id L) Function.injective_id hf

/-- The two generators of each free factor form a free quartet together. -/
theorem freeFour {p q : L} {u v : X} (hp : FreePair p q) (hu : FreePair u v) :
    FreeFour (left L X p) (left L X q) (right L X u) (right L X v) := by
  let e : FreeGroup (Fin 4) →* CP F F :=
    FreeGroup.lift ![left F F x, left F F y, right F F x, right F F y]
  let d : CP F F →* FreeGroup (Fin 4) :=
    lift (FreeGroup.lift (fun b : Bool => FreeGroup.of (if b then 1 else 0)))
      (FreeGroup.lift (fun b : Bool => FreeGroup.of (if b then 3 else 2)))
  have hd : d.comp e = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [e, d, x, y]
  have he : Function.Injective e :=
    Function.LeftInverse.injective (show Function.LeftInverse d e from
      fun w => DFunLike.congr_fun hd w)
  let f : F →* L := FreeGroup.lift (fun b : Bool => if b then q else p)
  let g : F →* X := FreeGroup.lift (fun b : Bool => if b then v else u)
  have h :
      FreeGroup.lift ![left L X p, left L X q, right L X u, right L X v] =
        (Monoid.Coprod.map f g).comp e := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [e, f, g, x, y, left, right]
  unfold FreeFour
  rw [h]
  exact (map_both_injective (f := f) (g := g) hp hu).comp he

end CP
end K516
